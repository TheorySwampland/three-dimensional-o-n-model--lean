module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Form.Conditional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The vacuum-subtracted form of a pair of overlapping planar
windows. All four relative entropies use the actual algebras of the
two windows, their intersection and their union. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Form

open Filter MeasureTheory Set
open UniqueCFT.Entropy.PulseWord.Algebra
open Corner.Linear (cost Supported Recovers relative_spectral recovers)
open Corner.Mix (Admissible Together reading_tendsto reading_mono direction_support weight_direction)
open Read.Mix (direction norm_direction value gain)
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N F P Q X Y : VonNeumannAlgebra H} {x y u v Ω : H}
    {S : ℕ → VonNeumannAlgebra H}

local notation "R" => Corner.Mix.reading

variable {A B : Set ℂ} {W : Set ℂ → VonNeumannAlgebra H}

theorem crossed_triple (w : Seamless W) (c : Crossed A B) :
    Triple (W (A ∩ B)) (W (A \ closure B)) (W (B \ closure A)) := by
  have h := w.planar
  exact ⟨h.matrix _ (c.first.inter c.last) (c.first_bounded.subset inter_subset_left),
    h.matrix _ (c.first.sdiff isClosed_closure) (c.first_bounded.subset sdiff_subset),
    h.matrix _ (c.last.sdiff isClosed_closure) (c.last_bounded.subset sdiff_subset),
    h.locality (disjoint_left.mpr fun _ hz hy => hy.2 (subset_closure hz.2)),
    h.locality (disjoint_left.mpr fun _ hz hy => hy.2 (subset_closure hz.1)),
    h.locality (disjoint_left.mpr fun _ hz hy => hy.2 (subset_closure hz.1))⟩

theorem crossed_union (w : Seamless W) (c : Crossed A B) :
    W (A ∪ B) = join (W A) (W (B \ closure A)) := by
  refine le_antisymm ((w.union_le c.first c.last c.first_bounded c.last_bounded).trans
    (join_le.mpr ⟨le_join_left ..,?_⟩))
    (join_le.mpr ⟨w.planar.isotone subset_union_left,
      w.planar.isotone (sdiff_subset.trans subset_union_right)⟩)
  rw [c.symm.glue w]
  exact join_mono (w.planar.isotone inter_subset_right) le_rfl

/-- The measured change after adding back the four relative entropies. -/
def corner (W : Set ℂ → VonNeumannAlgebra H) (A B : Set ℂ) (x Ω : H) : ℝ :=
  ‖x‖^2 * ((info (direction x) W A B).toReal - (info Ω W A B).toReal) +
    R (W A) x Ω + R (W B) x Ω - R (W (A ∩ B)) x Ω - R (W (A ∪ B)) x Ω

structure Finite (W : Set ℂ → VonNeumannAlgebra H) (A B : Set ℂ) (x Ω : H) : Prop where
  relative : Admissible (W (A ∪ B)) x Ω
  charge : x ≠ 0 → info (direction x) W A B ≠ ⊤

theorem Finite.domain (d : Finite W A B x Ω) (w : Seamless W) (c : Crossed A B) :
    Domain (W (A ∩ B)) (W (A \ closure B)) (W (B \ closure A)) x Ω := by
  refine ⟨by rw [← c.glue w,← crossed_union w c]; exact d.relative,?_⟩
  intro hx
  rw [← c.glue w,← info_left w c]
  exact d.charge hx

theorem corner_eq (w : Seamless W) (c : Crossed A B) (x Ω : H) :
    corner W A B x Ω =
      conditional (W (A ∩ B)) (W (A \ closure B)) (W (B \ closure A)) x Ω -
        ‖x‖^2 * (info Ω W A B).toReal := by
  have hd : W B = join (W (A ∩ B)) (W (B \ closure A)) := by
    rw [inter_comm]
    exact c.symm.glue w
  rw [corner,conditional,information,← c.glue w,← hd,← crossed_union w c,← info_left w c]
  ring

theorem mass (he : Together M x y u v) :
    ‖x‖^2 + ‖y‖^2 = ‖u‖^2 + ‖v‖^2 := by
  have h := congrArg Complex.re (he _ (one_mem _))
  simp only [Complex.add_re,expect_apply,one_apply_eq_self] at h
  simp only [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  exact h

variable [TopologicalSpace.SeparableSpace H]

theorem corner_sum (w : Seamless W) (c : Crossed A B) (hΩ : ‖Ω‖ = 1)
    (he : Together (W (A ∪ B)) x y u v) (hx : Finite W A B x Ω) (hy : Finite W A B y Ω)
    (hu : Finite W A B u Ω) (hv : Finite W A B v Ω) :
    corner W A B x Ω + corner W A B y Ω = corner W A B u Ω + corner W A B v Ω := by
  have hm := congrArg (fun t => t * (info Ω W A B).toReal) (mass he)
  rw [crossed_union w c,c.glue w] at he
  have hh := (crossed_triple w c).sum he hΩ (hx.domain w c) (hy.domain w c)
    (hu.domain w c) (hv.domain w c)
  simp only [corner_eq w c]
  linarith only [hh,hm]

theorem corner_local (w : Seamless W) (c : Crossed A B) (hΩ : ‖Ω‖ = 1)
    (he : ∀ a ∈ W (A ∪ B), expect x a = expect y a)
    (hx : Finite W A B x Ω) (hy : Finite W A B y Ω) :
    corner W A B x Ω = corner W A B y Ω :=
  add_right_cancel (corner_sum w c hΩ (fun a ha => congrArg (· + expect x a) (he a ha))
    hx hx hy hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Form
