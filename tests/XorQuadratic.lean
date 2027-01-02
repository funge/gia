import XorQuadraticRuns
import AuditPolicy

namespace GeneralizedIntervalArithmetic.XorQuadraticChecks
open XorQuadratic
open XorBlocks (Point)
open XorGrid (seven Five)
open XorTerminal (run)
open SigmoidXorTraining (start)

set_option maxRecDepth 64000
set_option maxHeartbeats 24000000

theorem prefix_link : run start 101024 = seven stop := continued

-- These twelve updates follow the first three fallback checks.
def left : Point := ⟨13844767632102985043,13844676860491563595,4615432347321124694,
  13849550426748589530,4624051143789164487⟩
def right : Point := ⟨13844767700644687154,13844676887029288512,4615432401245231967,
  13849550493702060270,4624051246317942619⟩
def words : List Point := eval% (XorShort.samples left 12)
def coeffs : Five Fit := eval% (fit left words)
def affine : XorShort.Window := eval% (XorShort.fit left words)

theorem accepted : check left right 12 coeffs words = true := by decide +kernel
theorem affine_fails : affine.check left = false := by decide +kernel

theorem interior :
    run (seven left) 6 = seven ⟨13844767666374869567,13844676873760862648,
      4615432374284067948,13849550460226329798,4624051195055098634⟩ :=
  ((replay accepted (initial:=seven left) (k:=0) rfl).2 5 (by decide)).trans (by decide +kernel)

-- Reject a path with the right endpoint and a corrupted intermediate
-- word, as well as an inconsistent coefficient and a length mismatch.
def badWords := words.modify 5 fun p => {p with c := p.c+1}
def badFit := {coeffs with d := {coeffs.d with quad := 0}}

theorem reject :
    check left right 12 coeffs badWords = false ∧
    check left right 12 badFit words = false ∧
    check left right 13 coeffs words = false ∧
    check left left 0 coeffs [] = false := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem shapes :
    (earlyPages.flatMap Prod.snd).length = 154 ∧
    ((earlyPages.flatMap Prod.snd).map Piece.count).count 1 = 52 ∧
    (million.map Piece.count) = [128] := by decide +kernel

end GeneralizedIntervalArithmetic.XorQuadraticChecks

-- Guard the shared evaluator as imported by both specializations.
#audit_namespace GeneralizedIntervalArithmetic.XorFormBatch
#audit_namespace GeneralizedIntervalArithmetic.XorQuadraticChecks
