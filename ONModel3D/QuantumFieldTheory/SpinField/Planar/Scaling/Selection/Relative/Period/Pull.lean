module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Frame
import Mathlib.Tactic.Ring

/-! Pull the two-point reading back by the very same matrix as
the discrete period. The identity holds for each finite table, so
no limit or uniform bound is needed on its positive orders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open Terminal Module MvPowerSeries
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read)

variable {ι R : Type} [Fintype ι] [CommRing R] {n : ℕ}

abbrev Table (ι R : Type) := ι → ι → R

def pull (K B : Table ι R) (i j : ι) : R :=
  ∑ a, ∑ b, K i a * K j b * B a b

theorem swap (K B : Table ι R) (hs : ∀ i j, B i j = B j i) (i j : ι) :
    pull K B i j = pull K B j i := by
  rw [pull,pull,Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm (K i a),hs]

theorem pull_map {S : Type} [CommRing S] [Algebra ℝ R] [Algebra ℝ S]
    (φ : R →ₐ[ℝ] S) (K B : Table ι R) (i j : ι) :
    φ (pull K B i j) = pull (fun i j => φ (K i j)) (fun i j => φ (B i j)) i j := by
  simp only [pull,map_sum,map_mul]

theorem pull_base [DecidableEq ι] {K : Table ι R} (B : Table ι R)
    (hK : ∀ i j, K i j = if i = j then 1 else 0) (i j : ι) :
    pull K B i j = B i j := by
  simp [pull,hK,ite_mul]

omit [Fintype ι] in
def project [Algebra ℝ R] (ψ : R →ₐ[ℝ] RealJet n) (K : Table ι R) : ι → Column ι n :=
  fun i j => (ψ (K i j)).val

theorem pair_smul (B : Table ι (Jet ℂ n)) (v w : Column ι n) (x : Jet ℂ n) :
    Axis.pair B v (x • w) = Axis.pair B v w * x := by
  change (∑ a, ∑ b, v a * (x • w) b * B a b) = (∑ a, ∑ b, v a * w b * B a b) * x
  simp only [Finset.sum_mul,Pi.smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

variable {F : ι → MvPowerSeries ι ℝ} {M : ℕ}
    {ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n} {D : Operator ι n}
    {K : Table ι (QuotientRing ι F M)}

theorem pair_project (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n)
    (K B : Table ι (QuotientRing ι F M)) (i j : ι) :
    (ψ (pull K B i j)).val = Axis.pair (project ψ B) (project ψ K i) (project ψ K j) := by
  let φ := (UniqueCFT.Rigidity.Arc.realForm n).val.comp ψ
  exact pull_map φ K B i j

variable [DecidableEq ι]

theorem Frame.transfer (h : Frame ψ D (project ψ K)) (B : Table ι (QuotientRing ι F M))
    (i j : ι) :
    (ψ (∑ l, pull K B i l * read F M (pderiv j (F l)))).val =
      Axis.pair (project ψ B) (project ψ K i) (D (project ψ K j)) := by
  let φ := (UniqueCFT.Rigidity.Arc.realForm n).val.comp ψ
  change φ (∑ l, pull K B i l * read F M (pderiv j (F l))) = _
  rw [← h.period,map_sum,map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul,pair_smul]
  exact congrArg (· * Axis.derivative ψ j l) (pair_project ψ K B i l)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end
