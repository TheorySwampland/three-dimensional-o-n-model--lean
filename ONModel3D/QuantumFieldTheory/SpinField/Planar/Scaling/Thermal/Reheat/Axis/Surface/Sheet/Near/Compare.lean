module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite two-panel comparison in the temperature band after any
exact record satisfying the thin-boundary estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian (boxSum)
open Equator.Window Equator.Window.Bridge
open Equator.Window.Ramp (Panel Label Rate Ready Gap sites truth)
open Equator.Window.Ramp.White (Tag labels)
open Equator.Window.Ramp.Shell
open Equator.Prior.Sheet (Thin)
open Detect (Row Coupling coupling_pos)
open UniqueCFT.Entropy (cmi)

variable {β : ℝ}
variable {c : Site} {r m : ℕ} {Λ J S U V : Finset Site} {H N M D C ν P Q K X T : ℝ}
    {μ : ProbabilityMeasure (SpinConfiguration 2)}
    {Ω : Type} [MeasurableSpace Ω] {ρ : ProbabilityMeasure Ω}

variable [Coupling β] in
theorem finite_info {L R : Panel} (l : L.support ⊆ Λ) (u : R.support ⊆ Λ)
    {I : Type} [Fintype I] (B : Equator.Window.Bridge.Channel ↥Λ I)
    (a : Detect.Window.Bridge.Calibration β μ D C ν) (s : Scale D C ν N M m)
    (g : Ramp.Gap c r J) (hmass : (r:ℝ) * Thermal.m β ≤ 1) (hw : 1 / g.width ≤ N) (hr : 8*N ≤ r)
    (hl : L.Fits g.left.band M) (hu : R.Fits g.right.band M)
    (hb : ∀ i, 0 ≤ B.amp i) (hv : ∀ z, B.price z ≤ 2 * (M / boxSum μ r))
    (ht : move c (box (4*r)) ⊆ Λ) (hd : 1 ≤ H) (ho : Thin S Q) :
    Detect.Window.Bridge.info β l u B μ r S ≤ control C D M m r H Q L.support R.support
      (fun x y => Detect.Window.Bridge.miss β μ S x y Λ) := by
  change _ ≤ 2 * coefficient C D M m r * (H^25 * (∑ x ∈ L.support, ∑ y ∈ R.support, Detect.Window.Bridge.miss β μ S x y Λ)
    + 2 * ((125 + 4500 * Q) * (r:ℝ)^3)^2 / H)
  rw [show 2 * coefficient C D M m r = 4 * coefficient C D M m r / 2 by ring,
    div_mul_eq_mul_div]
  refine Channel.info_le _ _ _ _ _ fun h hh k hk => ?_
  unfold Channel.total
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ =>
    Detect.Window.Bridge.pair (S := S) l u B a s g hmass hw hr hl hu hb hv ht hh hk hd i j).trans ?_
  simp only [← mul_sum]
  rw [site_pair_sum,← mul_assoc, mul_comm (coefficient C D M m r)]
  have hr' : 1 ≤ r := by exact_mod_cast (show (1:ℝ) ≤ r by linarith only [s.large,hr])
  exact mul_le_mul_of_nonneg_left
    (Equator.Prior.Sheet.risk_sum ho hr' hd (hl.1.trans (band_cover g.left)) (hu.1.trans (band_cover g.right)) _)
    (mul_nonneg (by norm_num) (coefficient_nonneg ..))

variable [Coupling β] in
theorem finite_cross {L R : Panel} {B : Finset Tag} (a : Detect.Window.Bridge.Calibration β μ D C ν) (s : Scale D C ν N M m)
    (g : Ramp.Gap c r J) (hmass : (r:ℝ) * Thermal.m β ≤ 1) (hw : 1 / g.width ≤ N) (hr : 8*N ≤ r)
    (σ : SpinConfiguration 2) (hx : 0 < X) (hp : T / X ≤ M / boxSum μ r)
    (hl : L.Fits g.left.band T) (hu : R.Fits g.right.band T)
    (hv : Limited B T) (h₁ : Disjoint B (tags L)) (h₂ : Disjoint B (tags R))
    (hs : S ⊆ Λ) (hd : ∀ j ∈ B, j.1 ∈ Λ) (ht : move c (box (4*r)) ⊆ Λ)
    (hh : 1 ≤ H) (ho : Thin S Q) :
    cmi (Ramp.White.H (volumeLaw β Λ 0 σ) X) L.read (labels S B) R.read ≤
      control C D M m r H Q L.support R.support (fun x y => Detect.Window.Bridge.miss β μ S x y Λ) := by
  have hc : move c (box (2*r)) ⊆ Λ := by
    intro x hx
    exact ht (in_cube.mpr ((in_cube.mp hx).trans (by exact_mod_cast (show 2*r ≤ 4*r by omega))))
  have l := hl.1.trans ((band_cover g.left).trans hc)
  have u := hu.1.trans ((band_cover g.right).trans hc)
  have he := (g.side.mono_left hl.1).mono_right hu.1
  have hf := (Layout.of_table B X hd).excess_eq (Layout.of_panel L X l)
    (Layout.of_panel R X u) σ (coupling_pos β).le hs h₁ h₂ (tags_apart he)
  rw [tags_read,tags_read] at hf
  rw [cmi_excess _ _ (Ramp.read_disjoint he)]
  refine hf.trans_le ?_
  have hz := Row.boxSum_pos a.free r
  have hB (x) : (table B X hd).price x ≤ 2 * (M / boxSum μ r) :=
    (table_price hd hx hv x).trans (mul_le_mul_of_nonneg_left hp (by norm_num))
  have hi := finite_info (L := panelUnit L X (boxSum μ r))
    (R := panelUnit R X (boxSum μ r)) l u (table B X hd) a s g hmass hw hr
    (panelUnit_fits hx hz hp hl) (panelUnit_fits hx hz hp hu)
    (fun _ => Real.sqrt_nonneg _) hB ht hh ho
  unfold Detect.Window.Bridge.info at hi
  rw [panelUnit_panel L X _ hz l,panelUnit_panel R X _ hz u] at hi
  exact hi

variable [Coupling β] in
theorem finite_mean (a : Detect.Window.Bridge.Calibration β μ D C ν) (s : Scale D C ν N M m)
    (g : Ramp.Gap c r J) (hmass : (r:ℝ) * Thermal.m β ≤ 1) (hw : 1 / g.width ≤ N) (hr : 8*N ≤ r)
    (σ : SpinConfiguration 2) (hx : 0 < X) (hp : T / X ≤ M / boxSum μ r)
    (L R : Panel) (Y : Ω → Finset Tag) (A : Ω → Finset Site)
    (hl : L.Fits g.left.band T) (hu : R.Fits g.right.band T)
    (hv : ∀ t, Limited (Y t) T)
    (h₁ : ∀ t, Disjoint (Y t) (tags L)) (h₂ : ∀ t, Disjoint (Y t) (tags R))
    (hs : ∀ t, A t ⊆ Λ) (hd : ∀ t, ∀ j ∈ Y t, j.1 ∈ Λ)
    (ht : move c (box (4*r)) ⊆ Λ) (hh : 1 ≤ H) (ho : ∀ t, Thin (A t) Q)
    (hP : 0 ≤ P) (w : Detect.Window.Bridge.Mean β μ ρ g.left.band g.right.band A Λ r P)
    (hi : Integrable (fun t => cmi (Ramp.White.H (volumeLaw β Λ 0 σ) X)
      L.read (labels (A t) (Y t)) R.read) ρ.toMeasure) :
    (∫ t, cmi (Ramp.White.H (volumeLaw β Λ 0 σ) X)
      L.read (labels (A t) (Y t)) R.read ∂ρ.toMeasure) ≤ loss C D M m H P Q := by
  refine Detect.Window.Bridge.sampled_miss C D M m hh hP w hi fun t => ?_
  refine (finite_cross a s g hmass hw hr σ hx hp hl hu (hv t) (h₁ t) (h₂ t)
    (hs t) (hd t) ht hh (ho t)).trans ?_
  exact control_subset hl.1 hu.1 hh fun x y => (Detect.Window.Bridge.miss_bounds a.free _ x y _).1

theorem finite_decay (a : Detect.Window.Bridge.Calibrated D C ν) (p q k : ℕ) (hk : 0 ≤ K) :
    ∀ᶠ N : ℝ in atTop, ∀ (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2)) [Coupling β],
      Row β μ → ∀ {c : Site} {r : ℕ} {J Λ : Finset Site} (g : Ramp.Gap c r J),
      (r:ℝ) * Thermal.m β ≤ 1 → 1 / g.width ≤ N → 8*N ≤ r → ∀ (σ : SpinConfiguration 2) {X T : ℝ},
      0 < X → T / X ≤ N^(96*p) / boxSum μ r →
      ∀ {Ω : Type} [MeasurableSpace Ω] (ρ : ProbabilityMeasure Ω) (L R : Panel)
        (Y : Ω → Finset Tag) (A : Ω → Finset Site),
      L.Fits g.left.band T → R.Fits g.right.band T → (∀ t, Limited (Y t) T) →
      (∀ t, Disjoint (Y t) (tags L)) → (∀ t, Disjoint (Y t) (tags R)) →
      (∀ t, A t ⊆ Λ) → (∀ t, ∀ j ∈ Y t, j.1 ∈ Λ) → move c (box (4*r)) ⊆ Λ →
      (∀ t, Thin (A t) (N^q)) →
      Detect.Window.Bridge.Mean β μ ρ g.left.band g.right.band A Λ r (K / N^(Equator.Window.Bridge.exponent p (q+k))) →
      Integrable (fun t => cmi (Ramp.White.H (volumeLaw β Λ 0 σ) X)
        L.read (labels (A t) (Y t)) R.read) ρ.toMeasure →
      (∫ t, cmi (Ramp.White.H (volumeLaw β Λ 0 σ) X)
        L.read (labels (A t) (Y t)) R.read ∂ρ.toMeasure) ≤ 1 / N^k := by
  filter_upwards [Detect.Window.Bridge.powers_order a.base p q k hk] with N hN
  obtain ⟨m,H,hh,s,he⟩ := hN
  intro β μ _ hμ c r J Λ g hmass hw hr σ X T hx hp Ω inst ρ L R Y A hl hu hv h₁ h₂ hs hd ht ho w hi
  have hn := s.large
  exact (finite_mean (a _ _ hμ) s g hmass hw hr σ hx hp L R Y A hl hu hv h₁ h₂ hs hd ht hh ho
    (by positivity) w hi).trans he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet
end
