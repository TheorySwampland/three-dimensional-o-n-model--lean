module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Port.Cap

/-! Several separated straight ends of a single cut. No endpoint is
required for a closed component of the cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring

open Filter Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Rim

structure Belt (ι : Type) (q s R : ℝ) (A C T : Set ℂ) where
  W : Set ℂ
  K : Set ℂ
  o : ℂ
  port : ι → Port s A C T
  span : Pairwise fun i j => 6*ρ*s ≤ ‖(port i).p - (port j).p‖
  hW : W ⊆ C
  hK : K ⊆ C \ W
  hAT : Disjoint A T
  hAC : Disjoint A C
  hTC : Disjoint T C
  extent : ∀ x ∈ A ∪ K ∪ W, ‖x-o‖ ≤ 100*R
  split : Apart (gap q s/1000) (A ∪ K) (T ∪ ((C \ W) \ K))
  guard : Apart (gap q s/1000) W (A ∪ T)
  far : ∀ x ∈ W, (∀ i, gap q s ≤ ‖x-(port i).p‖) →
    ∀ y ∉ T ∪ C, gap q s/1000 ≤ ‖x-y‖

namespace Belt

variable {ι : Type} {q s R : ℝ} {A C T : Set ℂ}
    (b : Belt ι q s R A C T) (ω : Circle × ℂ)

def tip (i : ι) : Finset Sweep.Site :=
  (b.port i).record q ω (sites ω C \ sites ω b.W)

open scoped Classical in
def core : Finset Sweep.Site :=
  (sites ω b.W).filter (fun x => ∃ i, ‖position ω x - (b.port i).p‖ < gap q s)

theorem tip_subset (i : ι) : b.tip ω i ⊆ sites ω C \ sites ω b.W :=
  (b.port i).record_le ..

theorem tip_disjoint (hs : 0 < s) (hu : q ≤ 1/8000) :
    Pairwise fun i j => Disjoint (b.tip ω i) (b.tip ω j) :=
  fun i j hij => (b.port i).record_disjoint (b.port j) hs hu (b.span hij) ω _

end Belt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring
end
