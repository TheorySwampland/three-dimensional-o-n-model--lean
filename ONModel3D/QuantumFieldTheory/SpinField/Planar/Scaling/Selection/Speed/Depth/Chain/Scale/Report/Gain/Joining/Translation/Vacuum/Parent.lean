module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Distant

/-! The denominator of every branch is the full parent partition, even if the microscopic or the parent marked set is nonempty. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum

open Reference Finset Logarithm
open Real (exp)
open Reference.Gas (difference)
open scoped Classical Topology

variable {I X : Type} {Y A : Type*} [CommRing A] [Algebra ℂ A]
    {G : Gas I} {H : Gas X} {P : I → Finset X} {S : Finset I}
    {U : I → Finset Y} {N : Y → Finset Y} {m rank : I → ℕ} {B : ℝ} {a : I → ℂ}

def ratioAt (φ : A →ₗ[ℂ] ℂ) (F : A) (G : Gas I) (V : I → A) (S D : Finset I) :=
  φ (F * G.partition V D) / φ (G.partition V S)

def parentRead (φ : A →ₗ[ℂ] ℂ) (F : A) (G : Gas I) (H : Gas X) (P : I → Finset X)
    (S D : Finset I) (rank : I → ℕ) (a : I → ℂ) (V : I → A) (M : Finset X)
    (b : Finset (Atom I)) :=
  ratioAt φ (F * activity G rank S a (suppress D V) b)
    (blocks H) (coarse H P G S rank a V) (parents H P G S)
    (distant H (parents H P G S) (enlarged P M b))

theorem Local.parentRead (h : Local G S U N m B a) (hr : Set.InjOn rank ↑S)
    (hp : ∀ i j, G.clash i j → ¬ H.Apart (P i) (P j))
    (V : I → A) (M : Finset X) (φ : A →ₗ[ℂ] ℂ) (F : A)
    {D : Finset I} (hd : D ⊆ S) (he : available H P S M ⊆ D) :
    ratioAt φ F G V S D =
      ∑ b ∈ selected G H P S M, Vacuum.parentRead φ F G H P S D rank a V M b := by
  rw [ratioAt,h.distant hr hp V M hd he,h.coarse hr hp V,exponential hr h.reserve.small,mul_smul_comm,
    map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_div_mul_left _ _ h.reserve.small.nonzero,
    mul_sum,map_sum,sum_div]
  refine sum_congr rfl fun b _ => ?_
  rw [← mul_assoc]
  rfl

theorem ratio_transport {E : Type*} [CommRing E] [Algebra ℂ E]
    {V : I → A} {W : I → E} {φ : A →ₗ[ℂ] ℂ} {ψ : E →ₗ[ℂ] ℂ}
    {F : A} {F' : E} {D : Finset I} (hd : D ⊆ S)
    (hz : ∀ t ∈ G.families S, φ (∏ i ∈ t, V i) = ψ (∏ i ∈ t, W i))
    (hf : ∀ t ∈ G.families S, t ⊆ D →
      φ (F * ∏ i ∈ t, V i) = ψ (F' * ∏ i ∈ t, W i)) :
    ratioAt φ F G V S D = ratioAt ψ F' G W S D := by
  have he : φ (G.partition V S) = ψ (G.partition W S) := by
    rw [Gas.partition,Gas.partition,map_sum,map_sum]
    exact sum_congr rfl hz
  rw [ratioAt,ratioAt,he]
  refine congrArg (· / _) ?_
  rw [Gas.partition,Gas.partition,mul_sum,mul_sum,map_sum,map_sum]
  refine sum_congr rfl fun t ht => ?_
  rw [filtered G hd,mem_filter] at ht
  exact hf t ht.1 ht.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum
end
