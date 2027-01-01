module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Case.Height
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Rescale the spatial arguments without changing the differentiated
parameters. The added constant disappears in every positive order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed Real Set
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_one cut_compact cut_mem cut_smooth)
open Equator.Quiet.Profile (codim gain gain_pos)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open scoped Topology ContDiff

namespace Parameter

variable {F : Frame} {w : Window} {a u v K D α U A B C L M t s ρ : ℝ} {x y z c : Point 2}
    {Ω f g : Point 2 → ℝ} {n m j : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}

variable {W : Point 2 → ℝ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : E → Point 2 → ℝ} {r : E}

variable {V : ℝ} {hν : IsFreeBoundaryState betaChi F.ν}


open Equator.Quiet.Profile.Insertion (PositiveSource CompactSource Pricing)
open Source.Tail (Mixture Patch)
open Moment.Trial (SourceData)
open Source.Expansion (compact affine)

variable {d : State w} {H : ℝ}

open Moment.Trial (Length Resources)
open Moment.Endpoint (Mode Active Bound)
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Interpolate (Controlled)

variable {G : Primitive.Control} {Y : Shell F.ν B G} {J : Site → ℝ}
  {p l R Z V q₀ M₀ E₀ : ℝ} {i : Fin 3} {e : Mode}

variable {Ω₀ : E → Point 2 → ℝ} {Q : ℝ} {hν : IsFreeBoundaryState betaChi F.ν}

variable {B₀ D₀ K₀ d₀ d₁ η ℓ δ ε : ℝ} {k : ℕ}

variable {W : Point 2 → ℝ}



def Limits (B ℓ D : ℝ) (q : E → Point 2 → ℝ) (r : E) (m : ℕ) :=
  ∀ j, 0 < j → j ≤ m → ∀ v : Fin j → E, (∀ i, ‖v i‖ ≤ 1) →
    let d := fun y => iteratedFDeriv ℝ j (fun t => q t y) r v
    (∀ y, ‖y‖ ≤ 4*ℓ → |d y| ≤ D) ∧
      ∀ y z, ‖y‖ ≤ 4*ℓ → ‖z‖ ≤ 4*ℓ → |d y-d z| ≤ D*(dist y z / B)

def units (B : ℝ) (q : E → Point 2 → ℝ) (r : E) :=
  Unit.lengths B (q r)

theorem units_smooth (h : ContDiff ℝ ∞ (Function.uncurry q)) (B : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (units B q)) :=
  (h.comp (contDiff_fst.prodMk ((contDiff_const (c := B)).smul contDiff_snd))).sub
    (contDiff_const (c := log B))

theorem units_order (B : ℝ) (q : E → Point 2 → ℝ) (r : E) (y : Point 2)
    (hj : 0 < j) :
    iteratedFDeriv ℝ j (fun t => units B q t y) r =
      iteratedFDeriv ℝ j (fun t => q t (B • y)) r := by
  cases j with
  | zero => omega
  | succ n => simp only [units,Unit.lengths,iteratedFDeriv_succ_eq_comp_right,fderiv_sub_const]

theorem Limits.real (h : Limits B ℓ D q r m) (hB : 1 ≤ B) (hd : 0 ≤ D)
    (w : Window) : Jet (shrink w ℓ) q r m D := by
  apply jet_of_bound hd
  intro j hj hm v hv
  obtain ⟨hh,hw⟩ := h _ hj hm v hv
  refine ⟨hh,fun y z hy hz _ => ?_⟩
  exact (hw z y hz hy).trans (mul_le_mul_of_nonneg_left
    (div_le_self dist_nonneg hB) hd)

theorem Limits.normal (h : Limits B ℓ D q r m) (hB : 0 < B) (hd : 0 ≤ D)
    (w : Window) : Jet (shrink w (ℓ/B)) (units B q) r m D := by
  have hl (y : Point 2) (hy : ‖y‖ ≤ 4*(shrink w (ℓ/B)).f) : ‖B • y‖ ≤ 4*ℓ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hB,mul_comm B,← le_div_iff₀ hB,mul_div_assoc]
    exact hy
  apply jet_of_bound hd
  intro j hj hm v hv
  obtain ⟨hh,hw⟩ := h _ hj hm v hv
  simp only [units_order _ _ _ _ hj]
  refine ⟨fun y hy => hh _ (hl _ hy),fun y z hy hz _ => ?_⟩
  have he := hw _ _ (hl z hz) (hl y hy)
  rwa [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hB,
    mul_div_cancel_left₀ _ hB.ne',← dist_eq_norm] at he

theorem limits {q : Point 2 → Point 2 → ℝ} (h : Directions m D B q)
    (r : Point 2) (hr : ‖r‖ ≤ 1) (ℓ : ℝ) : Limits B ℓ D q r m := by
  intro j hj hm v hv
  obtain ⟨hh,hw⟩ := h r hr _ hj hm v hv
  exact ⟨fun y _ => hh _,fun y z _ _ => hw _ _⟩

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
