import XorThousandTo100
import XorThousandTo200
import XorThousandTo300
import XorThousandTo400
import XorThousandTo500
import XorThousandTo600
import XorThousandTo700
import XorThousandTo800
import XorThousandTo900
import XorThousandTo1000

namespace GeneralizedIntervalArithmetic.XorThousand

theorem blocks (k : ℕ) (hk : k < 200) : block k = true := by
  have all (a : Fin 10) (b : Fin 20) : block (20*a.val+b.val) = true := by
    fin_cases a
    · exact through100 b
    · exact through200 b
    · exact through300 b
    · exact through400 b
    · exact through500 b
    · exact through600 b
    · exact through700 b
    · exact through800 b
    · exact through900 b
    · exact through1000 b
  have h := all ⟨k/20,by omega⟩ ⟨k%20,by omega⟩
  simpa only [Nat.div_add_mod] using h

end GeneralizedIntervalArithmetic.XorThousand
