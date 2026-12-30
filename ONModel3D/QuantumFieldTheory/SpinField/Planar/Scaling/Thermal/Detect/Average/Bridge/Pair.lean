module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.High
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Profile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Use both real coordinates at each endpoint, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Bridge

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Bridge

section

variable {β : ℝ}

noncomputable section

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian (boxSum)
open NonGaussian.Threshold (boxSum_pos)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (observedSites)
open Ramp (Panel)
open Window.Prediction (Profile)
open Thermal.Dose (arm)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
variable {c : Site} {r m : ℕ} {Λ J S U V : Finset Site} {H N M D C ν : ℝ}
    {μ : ProbabilityMeasure (SpinConfiguration 2)} {L R Y : Ramp.Panel}

variable (l : L.support ⊆ Λ) (u : R.support ⊆ Λ) {K : Type} [Fintype K] (B : Channel ↥Λ K)

variable [Coupling β] in
theorem pair (a : Calibration β μ D C ν) (s : Scale D C ν N M m)
    (g : Ramp.Gap c r J) (hmass : (r:ℝ) * Thermal.m β ≤ 1) (hw : 1 / g.width ≤ N) (hr : 8*N ≤ r)
    (hl : L.Fits g.left.band M) (hu : R.Fits g.right.band M)
    (hb : ∀ i, 0 ≤ B.amp i) (hv : ∀ z, B.price z ≤ 2 * (M / NonGaussian.boxSum μ r))
    (ht : move c (box (4*r)) ⊆ Λ)
    {h k : ℝ} (hh : h ∈ Set.Icc (0:ℝ) 1) (hk : k ∈ Set.Icc (0:ℝ) 1) (hd : 1 ≤ H)
    (i : ↥L.support × Fin 2) (j : ↥R.support × Fin 2) :
    ((panel L (NonGaussian.boxSum μ r) l).amp i * (panel R (NonGaussian.boxSum μ r) u).amp j)^2 *
      (reports l u B (NonGaussian.boxSum μ r) h k).moment (NonGaussian.Bridge.freeGraph (coupling_pos β).le Λ) (NonGaussian.Bridge.Prediction.observedSites Λ S)
        i.2 j.2 ⟨i.1.val, l i.1.property⟩ ⟨j.1.val, u j.1.property⟩ 2 ≤
      coefficient C D M m r * risk r S H (fun x y => miss β μ S x y Λ) i.1.val j.1.val := by
  have hx := Row.boxSum_pos a.free r
  have hD := zero_lt_one.trans_le a.one
  have vg := Window.Prediction.volume a.free D r
  have hg : NonGaussian.boxSum μ r ≤ ((r:ℝ)+1)^3 * (D * Window.Prediction.magnetic μ r)^2 := by
    rw [vg]
    exact le_mul_of_one_le_left hx.le (one_le_pow₀ a.one)
  let A := reports l u B (NonGaussian.boxSum μ r) h k
  let x : ↥Λ := ⟨i.1.val, l i.1.property⟩
  let y : ↥Λ := ⟨j.1.val, u j.1.property⟩
  have hm := s.price
  have he : ∀ z, A.price z ≤ 6 * M * D^2 / (((r:ℝ)+1)^3 * (D * Window.Prediction.magnetic μ r)^2) := by
    intro z
    rw [vg,mul_comm (D^2)]
    exact (reports_price l u B hx hm hl hu hv hh hk z).trans_eq
      (mul_div_mul_right _ _ (pow_ne_zero 2 hD.ne')).symm
  obtain ⟨G,hG,ha,hGr⟩ := a.window r hmass
  rw [← hGr] at hg he
  have hc := lattice_second (S := S) a.free hG ha g s.large hw hr s.radius s.cost hg ht
    A (reports_nonneg l u B _ _ _ hb) (show 0 ≤ 6 * M * D^2 by positivity) he s.small hd x y
    (hl.1 i.1.property) (hu.1 j.1.property) i.2 j.2
  rw [hGr] at hc
  have hb : ((panel L (NonGaussian.boxSum μ r) l).amp i * (panel R (NonGaussian.boxSum μ r) u).amp j)^2 ≤
      (M / NonGaussian.boxSum μ r)^2 := by
    rw [mul_pow, sq (M / _)]
    exact mul_le_mul (panel_sq L _ l hx hl i) (panel_sq R _ u hx hu j)
      (sq_nonneg _) (div_nonneg hm hx.le)
  have hp : 0 ≤ A.moment (NonGaussian.Bridge.freeGraph (coupling_pos β).le Λ) (NonGaussian.Bridge.Prediction.observedSites Λ S) i.2 j.2 x y 2 :=
    integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  refine (mul_le_mul hb hc hp (sq_nonneg _)).trans_eq ?_
  change _ = coefficient C D M m r * risk r S H (fun a b => miss β μ S a b Λ) x.val y.val
  rw [risk,miss_at,← mul_assoc]
  congr 1
  rw [coefficient,mul_pow D (Window.Prediction.magnetic μ r), Window.Prediction.magnetic_sq a.free]
  field_simp

variable (β) in
variable [Coupling β] in
def info (μ : ProbabilityMeasure (SpinConfiguration 2)) (r : ℕ) (S : Finset Site) :=
  B.info (panel L (NonGaussian.boxSum μ r) l) (panel R (NonGaussian.boxSum μ r) u)
    (NonGaussian.Bridge.freeGraph (coupling_pos β).le Λ) (NonGaussian.Bridge.Prediction.observedSites Λ S)

variable [Coupling β] in
theorem finite_info_base (a : Calibration β μ D C ν) (s : Scale D C ν N M m)
    (g : Ramp.Gap c r J) (hmass : (r:ℝ) * Thermal.m β ≤ 1) (hw : 1 / g.width ≤ N) (hr : 8*N ≤ r)
    (hl : L.Fits g.left.band M) (hu : R.Fits g.right.band M)
    (hb : ∀ i, 0 ≤ B.amp i) (hv : ∀ z, B.price z ≤ 2 * (M / NonGaussian.boxSum μ r))
    (ht : move c (box (4*r)) ⊆ Λ)
    (hd : 1 ≤ H) {Q : ℝ} (ho : ∃ K : Finset (Site × Site), S = K.biUnion Stress.Fixed.Construction.Displacement.Report.Layer.rect ∧ (K.card : ℝ) ≤ Q) :
    info β l u B μ r S ≤
      2 * coefficient C D M m r * (H^25 * (∑ x ∈ L.support, ∑ y ∈ R.support, miss β μ S x y Λ)
        + 2 * ((125 + 4500 * Q) * (r:ℝ)^3)^2 / H) := by
  rw [show 2 * coefficient C D M m r = 4 * coefficient C D M m r / 2 by ring,
    div_mul_eq_mul_div]
  refine Channel.info_le _ _ _ _ _ fun h hh k hk => ?_
  unfold Channel.total
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ =>
    pair (S := S) l u B a s g hmass hw hr hl hu hb hv ht hh hk hd i j).trans ?_
  simp only [← mul_sum]
  rw [site_pair_sum,← mul_assoc, mul_comm (coefficient C D M m r)]
  have hr' : 1 ≤ r := by exact_mod_cast (show (1:ℝ) ≤ r by linarith only [s.large,hr])
  exact mul_le_mul_of_nonneg_left
    (risk_sum hr' hd (hl.1.trans (band_cover g.left)) (hu.1.trans (band_cover g.right)) ho _)
    (mul_nonneg (by norm_num) (coefficient_nonneg ..))

end

end

section

variable {β : ℝ}

noncomputable section

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian (boxSum)
open NonGaussian.Threshold (boxSum_pos)
open Ramp.White (Tag labels)
open Ramp (Panel)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open UniqueCFT.Entropy (cmi)
variable {c : Site} {r m : ℕ} {Λ J S U : Finset Site} {H N M E C ν Q X : ℝ}
    {μ : ProbabilityMeasure (SpinConfiguration 2)} {L R Y : Ramp.Panel} {D : Finset Ramp.White.Tag}

variable [Coupling β] in
theorem finite_cross_scaled (a : Calibration β μ E C ν) (s : Scale E C ν N M m)
    (g : Ramp.Gap c r J) (hmass : (r:ℝ) * Thermal.m β ≤ 1) (hw : 1 / g.width ≤ N) (hr : 8*N ≤ r)
    (σ : SpinConfiguration 2) (hx : 0 < X) {T : ℝ} (hp : T / X ≤ M / NonGaussian.boxSum μ r)
    (hl : L.Fits g.left.band T) (hu : R.Fits g.right.band T)
    (hv : Limited D T) (h₁ : Disjoint D (tags L)) (h₂ : Disjoint D (tags R))
    (hs : S ⊆ Λ) (hd : ∀ j ∈ D, j.1 ∈ Λ) (ht : move c (box (4*r)) ⊆ Λ)
    (hh : 1 ≤ H) (ho : ∃ K : Finset (Site × Site), S = K.biUnion Stress.Fixed.Construction.Displacement.Report.Layer.rect ∧ (K.card : ℝ) ≤ Q) :
    cmi (Ramp.White.H (volumeLaw β Λ 0 σ) X) L.read (Ramp.White.labels S D) R.read ≤
      control C E M m r H Q L.support R.support (fun x y => miss β μ S x y Λ) := by
  have hc : move c (box (2*r)) ⊆ Λ := by
    intro x hx
    exact ht (in_cube.mpr ((in_cube.mp hx).trans (by exact_mod_cast (show 2*r ≤ 4*r by omega))))
  have l := hl.1.trans ((band_cover g.left).trans hc)
  have u := hu.1.trans ((band_cover g.right).trans hc)
  have he := (g.side.mono_left hl.1).mono_right hu.1
  have hf := (Layout.of_table D X hd).excess_eq (Layout.of_panel L X l)
    (Layout.of_panel R X u) σ (coupling_pos β).le hs h₁ h₂ (tags_apart he)
  rw [tags_read,tags_read] at hf
  rw [cmi_excess _ _ (Ramp.read_disjoint he)]
  refine hf.trans_le ?_
  have hz := Row.boxSum_pos a.free r
  have hB (x) : (Bridge.table D X hd).price x ≤ 2 * (M / NonGaussian.boxSum μ r) :=
    (table_price hd hx hv x).trans (mul_le_mul_of_nonneg_left hp (by norm_num))
  have hi := finite_info_base (L := panelUnit L X (NonGaussian.boxSum μ r))
    (R := panelUnit R X (NonGaussian.boxSum μ r)) l u (Bridge.table D X hd) a s g hmass hw hr
    (panelUnit_fits hx hz hp hl) (panelUnit_fits hx hz hp hu)
    (fun _ => Real.sqrt_nonneg _) hB ht hh ho
  unfold Bridge.info at hi
  rw [panelUnit_panel L X _ hz l,panelUnit_panel R X _ hz u] at hi
  exact hi

end

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Bridge
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Bridge.High

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Bridge
open Scaling.Equator.Window.Bridge.High

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (boxSum)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {E C γ : ℝ}

theorem bound (b : Calibrated E C γ) (M : ℝ) {p : ℕ} (hp : 0 < p) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)) [Coupling β],
      Row β ν → Bound β ν M p K := by
  let F := 4*C*C*shrink (2*p) C γ (4*M*E^2)
  have hE := zero_lt_one.trans_le b.base.one
  have hC := zero_lt_one.trans_le b.base.constant
  have hd := shrink_pos (2*p) C γ (4*M*E^2)
  refine ⟨(F*E)^(2*p),by unfold F; positivity,?_⟩
  intro β ν _ hν Λ I hI R A D ξ x hmass hx hD hA hs i
  have a := b β ν hν
  obtain ⟨G,hG,ha,hGR⟩ := a.window R hmass
  have hb : β ∈ Set.Icc 0 NonGaussian.betaChi := ⟨(coupling_pos β).le,coupling_le β⟩
  have ht (k) : A.price k ≤ 4*M*E^2 / (((R:ℝ)+1)^3 * (E * Window.Prediction.magnetic ν R)^2) := by
    rw [Window.Prediction.volume a.free,mul_comm (E^2),mul_div_mul_right _ _ (pow_ne_zero 2 hE.ne')]
    exact hs k
  rw [← hGR] at ht
  refine (Infrared.Panel.White.Matched.at_precision (by positivity : 0 < 2*p)
    (even_two_mul p) hb hG (fun t _ => ha t) A D ξ hx hD hA ht i).trans_eq ?_
  rw [hGR]
  change (F * (E * Window.Prediction.magnetic ν R))^(2*p) = _
  rw [← Detect.Window.Prediction.magnetic_sq a.free,← pow_mul,← mul_assoc,mul_pow (F*E)]

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Bridge.High
end
