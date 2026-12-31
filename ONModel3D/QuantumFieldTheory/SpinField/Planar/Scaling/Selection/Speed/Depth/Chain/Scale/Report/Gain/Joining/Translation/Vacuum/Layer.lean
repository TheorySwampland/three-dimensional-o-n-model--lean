module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Site

/-! One complex scalar extraction leaves exactly the centered objects and their connected marked corrections. Insertions are kept in the same algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum

open Reference Finset Logarithm
open Real (exp)
open Reference.Gas (difference)
open scoped Classical Topology

variable {I X A : Type*} [CommRing A] [Algebra ℂ A]
    {G : Gas I} {s : Finset I} {U : I → Finset X}
    {N : X → Finset X} {m rank : I → ℕ} {B : ℝ} {a : I → ℂ}

def residual (G : Gas I) (rank : I → ℕ) (s : Finset I) (a : I → ℂ) (V : I → A) :=
  ∑ b ∈ G.families s, ∑ q ∈ (G.marked s b).powerset,
    (∏ f ∈ q, correction G rank a f) • (∏ i ∈ b, (V i - algebraMap ℂ A (a i)))

theorem Local.factor (h : Local G s U N m B a) (hr : Set.InjOn rank ↑s)
    (V : I → A) : G.partition V s = G.partition a s • residual G rank s a V :=
  remove h.reserve.small hr V (LinearMap.id (R := ℂ) (M := A))

theorem Local.nonzero (h : Local G s U N m B a) (hr : Set.InjOn rank ↑s)
    (V : I → A) (φ : A →ₗ[ℂ] ℂ) :
    φ (G.partition V s) ≠ 0 ↔ φ (residual G rank s a V) ≠ 0 := by
  rw [h.factor hr,map_smul,smul_eq_mul,mul_ne_zero_iff]
  exact and_iff_right h.reserve.small.nonzero

theorem Local.ratio (h : Local G s U N m B a) (hr : Set.InjOn rank ↑s)
    (V : I → A) (φ : A →ₗ[ℂ] ℂ) (F : A) :
    φ (F * G.partition V s) / φ (G.partition V s) =
      φ (F * residual G rank s a V) / φ (residual G rank s a V) := by
  rw [h.factor hr,mul_smul_comm,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    mul_div_mul_left _ _ h.reserve.small.nonzero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum
end
