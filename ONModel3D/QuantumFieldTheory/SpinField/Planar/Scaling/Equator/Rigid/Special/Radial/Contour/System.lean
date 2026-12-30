module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.System
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Flow.Insert
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The moving label can be read in a fixed intermediate plane at every
time. Its norm there may depend on the label except at the initial time.
This gives the same packing argument with a single wall cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell

open Filter MeasureTheory StatisticalMechanics
open Motion (Start Plates WallCost change_plane)
open Selection.Threshold (Fiber band)
open Detection.Mixing (distance factor factor_pos factor_mono Priced Local PositivePlane RegularHeat
  borel)
open Detection.Positive.Cross (Frame)
open Stress.Fixed (Observable)
open Stress.Fixed.Construction.WallGate (cost_inner)
open scoped Topology InnerProductSpace

variable {ι : Type*} {l : Filter ι} {X : ι → Observable} {r N : ι → ℕ}
    {P : Fiber} [CompleteSpace P.E] {C : Frame P l} {S : Motion P} {M L ρ U D : ℝ}
    {G : Slots → ℝ → ℝ}

/-- A common active-kernel constant for locally translating the slots. -/
def insertCost := Selection.Network.Eliminate.Origin.Cap.Flow.inserts.choose

structure Contour (l : Filter ι) (X : ι → Observable) (r : ι → ℕ)
    (ρ M L : ℝ) (G : Slots → ℝ → ℝ) : Prop where
  start : ∀ s, Valid s → Start l X r (Packing.sites s) M L (G s 0)
  bounded : ∃ R ≥ (0:ℝ), ∀ s, Valid s → ∀ t ∈ Set.Icc (0:ℝ) 1,
    Start l X r (Packing.sites s) M R (G s t)
  ward : Ward ρ G ∨ Selection.Network.Eliminate.Origin.Cap.Inserts insertCost ρ G

def Contours (C : Frame P l) (S : Motion P) (N : ι → ℕ) (M : ℝ) (J : ℕ) : Prop :=
  ∀ b > (0:ℝ), ∀ r : ι → ℕ, Tendsto (fun i => (r i:ℝ)/N i) l (𝓝 b) →
  ∀ X : ι → Observable, ∀ U > (0:ℝ), Priced l r X U →
    ∀ L : ℝ, ∀ x ∈ band P.heat L, ∃ G : Slots → ℝ → ℝ,
      Contour l X r (factor J) M ‖S.initial x‖ G ∧
      Tendsto (fun i => ⟪borel (distance (r i) J) (X i),
        C.lift i (S.terminal (2*(factor J*b)) x)⟫_ℝ) l (𝓝 (G [] 1))

private theorem extend_bound {t : ℝ} (hD : WallCost D) (hd : 0 < D)
    (hm : 0 ≤ M) (hl : 0 ≤ L) (hu : 0 ≤ U) (hx : Priced l r X U)
    (h : ∀ s, Valid s → Start l X r (Packing.sites s) M L (G s t))
    (s : Slots) (hs : Packing.History fraction s) :
    ‖extend G s t‖ ≤ Packing.density (D*M) s * (D^2*U*L) := by
  by_cases hi : Inside s
  · rw [extend_eq hi,Real.norm_eq_abs]
    exact (h s ⟨hs,hi⟩).bound hD hd hu hx
  rw [show extend G s t = 0 from ite_eq_right hi,norm_zero]
  exact mul_nonneg (Packing.density_nonneg (by positivity) _) (by positivity)

private theorem contour_step {δ t : ℝ}
    (hw : Ward ρ G ∨ Selection.Network.Eliminate.Origin.Cap.Inserts insertCost ρ G)
    (hle : insertCost/ρ ≤ δ) {s : Slots}
    (ha : Packing.Active area fraction δ s (kernel (Packing.sites s) ρ t))
    (hs : Packing.History fraction s) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ K : QFTInfra.Foundation.Point 2 → Entry → ℝ,
      Packing.Active area fraction δ s K ∧
      AEStronglyMeasurable (Packing.addOne (extend G) s t K) area ∧
      HasDerivAt (extend G s) (∫ y, Packing.addOne (extend G) s t K y ∂area) t := by
  rcases hw with hw|hw
  · exact hw.step ha hs ht
  by_cases hi : Inside s
  · obtain ⟨K,hK,hm,hd⟩ := hw s ⟨hs,hi⟩ t ht
    exact ⟨K,hK.mono fun _ h => ⟨h.1.trans hle,h.2⟩,hm,hd⟩
  refine ⟨_,ha,?_⟩
  have he : extend G s = fun _ => 0 := by ext; exact ite_eq_right hi
  have hz (y : QFTInfra.Foundation.Point 2) (j : Entry) : extend G ((y,j)::s) t = 0 :=
    ite_eq_right (fun hh => hi ((inside_cons j).mp hh).2)
  have h₀ : Packing.addOne (extend G) s t (kernel (Packing.sites s) ρ t) = fun _ => 0 := by
    funext y
    simp [Packing.addOne,hz]
  rw [h₀,he,integral_zero]
  exact ⟨aestronglyMeasurable_const,hasDerivAt_const _ _⟩

set_option maxHeartbeats 600000 in
theorem Contour.estimate {δ B : ℝ} {K : ℕ} (h : Contour l X r ρ M L G)
    (hD : WallCost D) (hd : 0 < D) (hm : 0 ≤ M) (hl : 0 ≤ L)
    (hu : 0 ≤ U) (hx : Priced l r X U) (hg : Packing.Geometry area fraction B K)
    (ha : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ s : Slots,
      Packing.Active area fraction δ s (kernel (Packing.sites s) ρ t))
    (hle : insertCost/ρ ≤ δ) (hδ : 0 ≤ δ) (hs : δ * (D*M) * Packing.rate fraction B K ≤ 1/2) :
    |G [] 1| ≤ 2 * (D^2*U*L) := by
  obtain ⟨R,hR,hr⟩ := h.bounded
  have hv : Packing.Hierarchy area fraction (D*M) δ (D^2*U*L) (D^2*U*R) (extend G) :=
    ⟨extend_bound hD hd hm hl hu hx h.start,
      fun s hs t ht => extend_bound hD hd hm hR hu hx (fun a ha => hr a ha t ht) s hs,
      fun s hs t ht => contour_step h.ward hle (ha t ht s) hs ht⟩
  have hb := hv.twice hg (by positivity) hδ (by positivity) (by positivity) hs
  rwa [extend_eq empty_inside,Real.norm_eq_abs] at hb

namespace Contours

universe u v w

def Uniform (M A : ℝ) (k : ℕ) : Prop :=
  ∀ {ι : Type u} {l : Filter ι} {P : Fiber.{v,w}} [CompleteSpace P.E] {C : Frame P l}
    {S : Motion P} {N : ι → ℕ}, Tendsto N l atTop → RegularHeat P → PositivePlane C →
    S.UnitStep → Plates C S N → Contours C S N M k →
    (∀ b > (0:ℝ), ∀ r : ι → ℕ, Tendsto (fun i => (r i:ℝ)/N i) l (𝓝 b) →
      Local C r (fun i => distance (r i) k)) → System C S N k A

theorem uniform (ht : Current.BoundedTwist) (hm : 0 ≤ M) :
    ∃ A > (0:ℝ), ∀ᶠ k in atTop, Uniform.{u,v,w} M A k := by
  obtain ⟨L₀,hL₀,hk⟩ := active
  let L := max L₀ insertCost
  have hL : 0 < L := hL₀.trans_le (le_max_left _ _)
  let := area_finite
  obtain ⟨B,K,hg⟩ := Packing.geometry (by simp [QFTInfra.Foundation.Point]) area_le
    fraction_pos fraction_le
  obtain ⟨D,hD,hd⟩ := cost_inner ht
  refine ⟨2*D^2,by positivity,?_⟩
  have hpow : Tendsto (fun k : ℕ => (2:ℝ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [eventually_ge_atTop 3,hpow.eventually
    (eventually_ge_atTop (L * (D * M) * Packing.rate fraction B K))] with k h₃ hb
  intro ι l P _ C S N hn hh hp hu ha hs hl
  refine ⟨h₃,by positivity,hp,fun x _ hx => ha.step hn hh hu x hx,ha.double hn,?_,hl⟩
  intro b h₀ r hr p hq
  have h₉ : 9 < factor k :=
    lt_of_lt_of_le (by norm_num [factor] : 9 < factor 3) (factor_mono h₃)
  have h₁ : 1 ≤ factor k := (by norm_num : (1:ℝ) ≤ 9).trans h₉.le
  refine change_plane ?_ ht hn h₀ (mul_lt_mul_of_pos_right h₉ h₀) hr (plate_limit hr k) hq
  have hpos := mul_pos (factor_pos k) h₀
  refine ⟨_,S.test_dense hh hpos,?_⟩
  rintro X U hU hx _ ⟨x,⟨d,hdx⟩,rfl⟩ ε he
  obtain ⟨G,hG,hlim⟩ := hs _ h₀ _ hr X U hU hx d x hdx
  have hrate : L / factor k * (D * M) * Packing.rate fraction B K ≤ 1/2 := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (factor_pos k)]
    exact hb.trans_eq (by unfold factor; ring)
  have h := hG.estimate hd hD hm (norm_nonneg _) hU.le hx hg
    (δ := L/factor k) (fun t ht s => (hk _ h₁ t ht s area).mono fun _ h =>
      ⟨h.1.trans (div_le_div_of_nonneg_right (le_max_left ..) (factor_pos k).le),h.2⟩)
    (div_le_div_of_nonneg_right (le_max_right ..) (factor_pos k).le)
    (div_nonneg hL.le (factor_pos k).le) hrate
  apply hlim.abs.eventually_le_const
  rw [S.test_norm hpos]
  rw [← mul_assoc,← mul_assoc] at h
  exact h.trans_lt (lt_add_of_pos_right _ he)

theorem system (ht : Current.BoundedTwist) (hn : Tendsto N l atTop) (hh : RegularHeat P)
    (hp : PositivePlane C) (hu : S.UnitStep) (ha : Plates C S N)
    (hm : 0 ≤ M) (hs : ∀ᶠ J in atTop, Contours C S N M J)
    (hl : ∀ᶠ J in atTop, ∀ b > (0:ℝ), ∀ r : ι → ℕ,
      Tendsto (fun i => (r i:ℝ)/N i) l (𝓝 b) → Local C r (fun i => distance (r i) J)) :
    ∃ A > (0:ℝ), ∀ᶠ J in atTop, System C S N J A := by
  obtain ⟨A,hA,h⟩ := uniform ht hm
  refine ⟨A,hA,?_⟩
  filter_upwards [hs,hl,h] with J hj hlocal hJ using hJ hn hh hp hu ha hj hlocal

end Contours
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell
end
