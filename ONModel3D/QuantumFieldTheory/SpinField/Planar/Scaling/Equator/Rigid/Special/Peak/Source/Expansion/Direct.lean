module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Paid.Seed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! At the innermost aperture a point may be left unmasked.
Its direct price can lose a power of the smoothing radius and
is valid even on the graph left after removing scalar cores. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion

open Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource Pricing expense)
open Equator.Quiet.Profile
open Source.Insertion (point_bounded)

structure Direct (F : Frame) (B : ℝ) (S : Finset Site) (X : Observable) (L : ℝ) : Prop where
  pos : 0 ≤ L
  bounded : IsBoundedObservable X
  support : DependsOn X (S : Set Site)
  bound : ∀ {f : Point 2 → ℝ}, PositiveSource f B → ∀ D, S ⊆ D →
    Price.mean D (F.site f) (fun σ => |X σ|) ≤ L

variable {F : Frame} {B L r : ℝ} {S T : Finset Site} {P : Pricing F.ν B}
    {X : Observable} {z w : Site}

theorem Direct.mono (h : Direct F B S X L) (ht : S ⊆ T) : Direct F B T X L :=
  ⟨h.pos,h.bounded,h.support.mono (Finset.coe_subset.mpr ht),
    fun hf D hd => h.bound hf D (ht.trans hd)⟩

theorem Direct.one (F : Frame) (B : ℝ) : Direct F B ∅ 1 1 := by
  have ho : IsBoundedObservable (1 : Observable) := .of_continuous continuous_const
  exact ⟨one_pos.le,ho,fun _ _ _ => rfl,
    fun _ _ _ => Price.mean_abs_le _ _ ho fun _ => abs_one.le⟩

def sensorPrice (F : Frame) (C : ℝ) := (F.ρ^3)⁻¹ * C

theorem sensor (h : F.Ready P r) (z : Site) :
    Direct F B (F.region z r) (F.point (F.position z)) (sensorPrice F P.L) := by
  have hp := h.smooth
  have hl := P.sensor.positive
  have hs := h.point_cover z
  refine ⟨by unfold sensorPrice; positivity,point_bounded hp _,Frame.point_support hp hs,?_⟩
  intro f hf D hd
  have hv : 2*F.ρ ≤ 1 := by linarith only [h.radius,h.room,h.small,hp]
  have ht := P.sensor.window rfl hp hv h.large h.sensor_size hf (z := z)
    (D := D) (fun w hw => hd (hs w hw))
  have hi := ht.linear.trans (mul_le_of_le_one_left hl.le ht.range.2)
  have he : (fun σ => |(F.ρ^3 • F.point (F.position z)) σ|) =
      F.ρ^3 • (fun σ => |F.point (F.position z) σ|) := by
    funext σ
    rw [Pi.smul_apply,smul_eq_mul,Pi.smul_apply,smul_eq_mul,abs_mul,
      abs_of_pos (pow_pos hp _)]
  rw [he,Price.mean_smul] at hi
  exact (le_inv_mul_iff₀ (pow_pos hp _)).mpr hi

theorem sensors (h : F.Ready P r) (z w : Site) :
    Direct F B (F.region z r ∪ F.region w r) (F.point (F.position z) * F.point (F.position w))
      ((F.ρ^3)⁻¹ ^ 2 * (P.L+P.L)) := by
  have hp := h.smooth
  have hl := P.sensor.positive
  have hz := sensor h z
  have hw := sensor h w
  refine ⟨by positivity,hz.bounded.mul hw.bounded,fun _ _ e => congrArg₂ (· * ·)
    ((hz.support.mono (Finset.coe_subset.mpr Finset.subset_union_left)) e)
    ((hw.support.mono (Finset.coe_subset.mpr Finset.subset_union_right)) e),?_⟩
  intro f hf D hd
  have hv : 2*F.ρ ≤ 1 := by linarith only [h.radius,h.room,h.small,hp]
  have hu := P.sensor.window rfl hp hv h.large h.sensor_size hf (z := z)
    (D := D) (fun x hx => hd (Finset.mem_union_left _ (h.point_cover z x hx)))
  have ht := P.sensor.window rfl hp hv h.large h.sensor_size hf (z := w)
    (D := D) (fun x hx => hd (Finset.mem_union_right _ (h.point_cover w x hx)))
  have hi : 0 ≤ (F.ρ^3)⁻¹ ^ 2 := by positivity
  refine (hu.mixed ht (hz.bounded.mul hw.bounded) hi ?_).trans ?_
  · intro σ
    refine le_trans ?_ (mul_le_mul
      (mul_le_mul_of_nonneg_left (Price.linear_le hu.range.1 _) hi)
      (Price.linear_le ht.range.1 _) (abs_nonneg _)
      (mul_nonneg hi (mul_nonneg hu.range.1.le (exp_pos _).le)))
    simp only [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (pow_pos hp 3)]
    field_simp
    exact le_rfl
  exact mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right (mul_nonneg hi hu.range.1.le) ht.range.2).trans
      (mul_le_of_le_one_right hi hu.range.2)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion
end
