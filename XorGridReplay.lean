import XorRunTo500
import XorRunTo1000
import XorRunTo1500
import XorRunTo2000
import XorRunTo2500
import XorRunTo3000
import XorRunTo3500
import XorRunTo4000
import XorRunTo4500
import XorRunTo5000
import XorRunTo5500
import XorRunTo6000
import XorRunTo6500
import XorRunTo7000
import XorRunTo7500
import XorRunTo8000
import XorRunTo8500
import XorRunTo9000
import XorRunTo9500
import XorRunTo10000

namespace GeneralizedIntervalArithmetic.XorGrid

-- Each module checks 500 updates, in 50 independent kernel reductions.
theorem blocks (k : ℕ) (hk : k < 1000) : block k = true := by
  have allBlocks (a : Fin 20) (b : Fin 50) : block (50*a.val+b.val) = true := by
    fin_cases a
    · exact through500 b
    · exact through1000 b
    · exact through1500 b
    · exact through2000 b
    · exact through2500 b
    · exact through3000 b
    · exact through3500 b
    · exact through4000 b
    · exact through4500 b
    · exact through5000 b
    · exact through5500 b
    · exact through6000 b
    · exact through6500 b
    · exact through7000 b
    · exact through7500 b
    · exact through8000 b
    · exact through8500 b
    · exact through9000 b
    · exact through9500 b
    · exact through10000 b
  have h := allBlocks ⟨k/50,by omega⟩ ⟨k%50,by omega⟩
  simpa only [Nat.div_add_mod] using h

end GeneralizedIntervalArithmetic.XorGrid
