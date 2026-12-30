module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Space.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Bump.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Draw.Copy
import ONModel3D.StatisticalMechanics.Cylinder
import Mathlib.Tactic.Positivity

/-! The smooth tile profiles in every ambient free volume.
A scalar estimate on finite graphs extends to any local free law
by continuity and the independence of the exterior convention. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Fit

open MeasureTheory StatisticalMechanics NonGaussian Critical Filter
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Equator.Window.Ramp.Budget.Trial.Relay (FreeExterior)
open Recovery.Letter
open Recovery.Letter.Restart
open Recovery.Layer.Match.Stair (Region)
open Bump
open Piece (Row)
open Block (width)
local notation "Ω" => SpinConfiguration 2

variable {ν μ : ProbabilityMeasure Ω} {q r L : ℕ} {t ε : ℝ}
    {c i : Site} {f : Row q r → RealTest}

private theorem ambient {s : Finset Site} {F : Ω → ℝ} (hμ : FreeExterior μ s)
    (hf : Continuous F) (hl : DependsOn F (s : Set Site))
    (h : ∀ Λ, s ⊆ Λ → (∫ σ, F σ ∂(volumeLaw betaChi Λ 0 (exterior 0)).toMeasure) ≤ ε) :
    (∫ σ, F σ ∂μ.toMeasure) ≤ ε := by
  let X : C(Ω,ℝ) := ⟨F,hf⟩
  rcases hμ with hμ | ⟨Λ,σ,hΛ,rfl⟩
  · have ht := (isFreeBoundaryState_iff_tendsto betaChi μ (fun _ => exterior 0)).mp hμ
    have hi := ((ProbabilityMeasure.continuous_integral_continuousMap X).tendsto _).comp ht
    refine le_of_tendsto hi ?_
    filter_upwards [eventually_subset_box s] with n hn
    exact h _ hn
  refine le_trans (le_of_eq ?_) (h Λ hΛ)
  refine (integral_volumeLaw betaChi Λ 0 σ X).trans
    (Eq.trans ?_ (integral_volumeLaw betaChi Λ 0 (exterior 0) X).symm)
  refine congrArg (finiteExpectation _ _ _) (funext fun y => hl fun x hx => ?_)
  simp [fillRegion,hΛ (show x ∈ s from hx)]

private theorem scalar (hν : IsFreeBoundaryState betaChi ν) (hq : 0 < q) (hr : 0 < r)
    (ht : 0 < t) (hR : 3*t < radius q r) (hf : Shape t f)
    (he : ∀ x y : ℝ, (2*(radius q r-3*t))^3 ≤ y → y ≤ x →
      x ≤ (2*(radius q r+2*t))^3 → discrepancy (factor (radius q r)) x y ≤ ε)
    (hL : 1 ≤ t * width L) (hμ : Region μ c L i) (k : Row q r × Fin 2) :
    (∫ σ, |Piece.read ν c L q r i σ k - read ν c L f i σ k| ∂μ.toMeasure) ≤ ε := by
  let R := radius q r
  let s := Piece.cell c L i k.1
  let a := around c L i (center k.1) (R-2*t)
  let b := around c L i (center k.1) (R+t)
  have hs : s ⊆ Block.tile c L i := Piece.subset_tile
  have ha : a ⊆ s := fun _ hx =>
    inside hq hr ((lower_in hR ht hL hx).trans_lt (sub_lt_self _ ht))
  have hb : s ⊆ b := fun _ hx => upper_in hL (enclosed hq hr hx)
  have hn : s.Nonempty := by
    have h : (box ⌊(R-2*t)*width L⌋₊).Nonempty :=
      ⟨0,mem_box_norm.mpr (by simp)⟩
    exact (show a.Nonempty from h.map).mono ha
  obtain ⟨hl,hu⟩ := ratio_bounds c i (center k.1) hR ht hL
  refine ambient (hμ.inside.mono hs)
    ((Signal.continuous_field _ _ _).sub (Signal.continuous_field _ _ _)).abs ?_ ?_
  · intro σ τ h
    exact congrArg abs (congrArg₂ (· - ·)
      (Signal.field_dependsOn s _ _ h) (Signal.field_dependsOn s _ _ h))
  intro Λ hΛ
  refine (difference (w := fun x => f k.1 (point c L i x)) hν hs hΛ hn ha
    (factor_pos (radius_pos hq hr)).le (fun _ _ => hf.bounded _ _)
    (fun _ hx => hf.flat _ _ (lower_in hR ht hL hx)) k.2).trans ?_
  exact he _ _ hl (ratio_mono L ha) ((ratio_mono L hb).trans hu)

theorem profiles (hν : IsFreeBoundaryState betaChi ν)
    (hq : 0 < q) (hr : 0 < r) (hε : 0 < ε) :
    ∃ (t : ℝ) (f : Row q r → RealTest), 0 < t ∧ Shape t f ∧
      (∀ (g : Symmetry.Space) j x, f (Symmetry.row q r g j) (Symmetry.point g x) = f j x) ∧
      ∀ᶠ L : ℕ in atTop, ∀ {μ : ProbabilityMeasure Ω} {c i : Site}, Region μ c L i →
        (∫ σ, ‖Piece.read ν c L q r i σ - read ν c L f i σ‖ ∂μ.toMeasure) ≤ ε := by
  let N : ℝ := Fintype.card (Row q r × Fin 2)
  have hn : 0 ≤ N := Nat.cast_nonneg _
  let d := ε / (N+1)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨t,ht,hR,he⟩ := margin (radius_pos hq hr) hd
  obtain ⟨f,hf,hg⟩ := Symmetry.shape ht hR
  refine ⟨t,f,ht,hf,hg,?_⟩
  have hu : Tendsto (fun L : ℕ => t * (width L : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp
      (show Tendsto width atTop atTop from tendsto_atTop_mono
        (fun L => show L ≤ width L by unfold width; omega) tendsto_id)).const_mul_atTop ht
  filter_upwards [hu.eventually (eventually_ge_atTop 1)] with L hL μ c i hμ
  let Y (σ : Ω) := Piece.read ν c L q r i σ - read ν c L f i σ
  have hc : Continuous Y := (Piece.continuous_read ν c L q r i).sub (continuous_read ν c L f i)
  have hi (k) (_ : k ∈ Finset.univ) : Integrable (fun σ => |Y σ k|) μ.toMeasure :=
    ((continuous_apply k).comp hc).abs.integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (integral_mono (hc.norm.integrable_of_hasCompactSupport (.of_compactSpace _))
    (integrable_finsetSum _ hi) ?_).trans ?_
  · intro σ
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mpr fun k => ?_
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun j => |Y σ j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ k)
  rw [integral_finsetSum _ hi]
  refine (Finset.sum_le_card_nsmul _ _ d (fun k _ => scalar hν hq hr ht hR hf he hL hμ k)).trans ?_
  rw [Finset.card_univ,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (show N ≤ N+1 from le_add_of_nonneg_right zero_le_one)
    hd.le).trans_eq (mul_div_cancel₀ _ (by positivity : N+1 ≠ 0))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Fit
end
