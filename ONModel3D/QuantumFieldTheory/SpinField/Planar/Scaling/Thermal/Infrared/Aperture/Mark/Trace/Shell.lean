module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Guard
import Mathlib.Tactic.Positivity

/-! Use the intact annulus at the prefix to price a shell. The
separation scale and both clocks fit inside the current record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace

open Filter
open scoped Topology InnerProductSpace

open MeasureTheory NonGaussian Bridge Bridge.Chain
open StatisticalMechanics.PhaseDiagram
open Long.Cone.Order
open Bridge.Chain.Marks (lag)
open Scaling.Record
open Contact (Annulus clock)
open Current.Twist.Row.Aperture.Chosen (ends)
open Current.Twist.Row.Aperture.Late (tube tube_seen tube_anti)
open Prediction (observedSites)
open Relative (block)
open scoped ENNReal Classical

variable {N v j t i s n d m : ℕ} {V : Annulus}

open Long.Cone.Calm (onSet cellMax crossing ballClock measurable_crossing measurable_cellMax
  measurable_ballClock crowd crowd_le measurable_crowd quota)
open Current.Twist.Row.Aperture.Chosen renaming volume → content
variable (τ : Length.Band)
local notation "ν" => XY.freeState τ
local notation "G" => Clock.graph τ N

open Long.Cone.Calm (legCoef ringCoef padCoef freeCount tupleFactor ringFloor bareCoef
  rate bedRate)
open Length.Ratio.Window (width_pos density_pos)
open Qualification (amplitude)
open Threshold (axial boxDensity)
open NearLeg (width)
variable {A B C C' : ℝ}

open Adaptive (axisStep ring around)

theorem shell_rate : ∃ d : ℕ, 4 ≤ d ∧ ∀ {A B : ℝ} {m : ℕ},
    1 ≤ A → 0 < B → Odd (m+2) → ∃ (a : ℕ) (K : ℝ), 0 < K ∧ ∀ (τ : Length.Band)
      {v j t s n N : ℕ}, Funds τ v N m B → Adaptive.Record (XY.freeState τ) (3/2) A v →
      j+t = v → d+1 ≤ t → a ≤ s → s+2 ≤ t → 1 ≤ n → 2^v ≤ N →
      ∀ (V : Annulus) {ε c : ℝ}, 0 < ε → 0 < c →
        exposure τ v (shell (N := N) V v (j+d)) ≤
          ENNReal.ofReal (K * Long.Cone.Calm.rate m t s (1/2) ε c (fraction v n)) * capital τ v +
          ENNReal.ofReal c * excess τ v n (shell (N := N) V v (j+d)) := by
  have hp : 0 ≤ (3/2:ℝ) := by norm_num
  have hp' : (3/2:ℝ) < 3 := by norm_num
  obtain ⟨d,hd,hguard⟩ := Guard.uniform
  refine ⟨d,hd,?_⟩
  intro A B m hA hB hm
  obtain ⟨D,C,hD,hC,hprice⟩ := Layer.priced_local hp hp' _ hm
  obtain ⟨C',hC',hst⟩ := Layer.stage hp hp' m
  let a := D+2
  have ha : D+2 ≤ 2^a := Nat.lt_two_pow_self.le
  have hQ := factor_nonneg m (zero_le_one.trans hA) hB.le hC hC'.le
  refine ⟨a,size B (factor m A B C C') a,size_pos hB hQ _,?_⟩
  intro b v j t s n M h hr hjt ht hds hs hn hN V ε c he hc
  have h0 : (0:Site) ∈ box M := by simp [Critical.mem_box_norm]
  have hv : 0 < v := by omega
  have hR := Tariff.ringFloor_pos (Length.Return.Active.band b) j
  have hω : 0 ≤ 1 / clock (XY.freeState b) v := one_div_nonneg.mpr (Clock.clock_pos b v).le
  have hic : 2*2^j + 1 ≤ 2^(j+2) := by
    have := Nat.one_le_two_pow (n := j)
    rw [pow_add]
    omega
  have hic' : D*2^(j+t-s) + 2*2^(j+t-s) ≤ 2^(v-(s-a)) := by
    rw [← add_mul,show v-(s-a) = a+(j+t-s) by omega,pow_add]
    exact Nat.mul_le_mul_right _ ha
  have hwidth : 4 * 2^j ≤ 2^(j+t-s) := by
    rw [show (4:ℕ)=2^2 by norm_num,← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  let P := shell (N := M) V v (j+d)
  have hclear (r : ↥(box M) → ℝ) (hr₀ : 0 ≤ r) (hrq : r ≤ 1) :
      Layer.GoodPads b r h0 (Finset.univ.filter (· ∈ P r)) (Guard.pad j) j ∧
      (∀ x ∈ P r, ringFloor (XY.freeState b) j ≤ around (Clock.graph b M) (ring (box M) j) r x) ∧
      ∀ x ∈ P r, x ∈ disk v M := by
    have hgood (x : ↥(box M)) (hx : x ∈ P r) :=
      hguard b (i := j) (x := x) (protected_site (i := j+d) (v := v) (by omega) hN hr₀ hrq hx) h0
    refine ⟨fun x hx => ?_,fun x hx => (hgood x hx).2.2.2,fun _ hx => hx.1.2⟩
    obtain ⟨h₁,h₂,h₃,-⟩ := hgood x (Finset.mem_filter.mp hx).2
    exact ⟨h₁,h₂,h₃⟩
  have hmain := hst b hD hC h0 (q := 1) (Pool := Set.univ) (σ := ends v) (τ := ends v)
    (l := [sample b v M]) (P := P) (Ball := disk v M) (Pn := panel v M) (φ := standard b v M)
    (lam := fun _ => 1) (ω := 1/clock (XY.freeState b) v) (R := ringFloor (XY.freeState b) j)
    (ε := ε) (ℓ := 2^(j+t-s)) (j := j) (n := n) (ic := j+2) (nc := t-2)
    (ic' := v-(s-a)) (nc' := s-a) (o := corner v) (c := ENNReal.ofReal c)
    (fun _ => zero_le_one) (fun u _ => hprice b h0 le_rfl u _ _ hwidth)
    (fun _ _ _ => Set.mem_univ _) zero_le_one le_rfl (shell_seen V v (j+d)) (by positivity)
    hR (standard_nonneg b v M) hω (standard_le b v M) he hclear (disk_mem hv)
    (ring_sub (by omega)) (axis_sub (by omega) hN) hic
    (fun y hy => by rw [show j+2+(t-2)=v by omega]; exact disk_val hy) hic'
    (fun y hy => by rw [show v-(s-a)+(s-a)=v by omega]; exact disk_val hy)
    (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top
  rw [panel_ends] at hmain
  change exposure b v P ≤ bill b m v M s a ε c (fees b v M m j t s n C C') (excess b v n P) at hmain
  exact hmain.trans (bill_le b h he hc hQ (shape_nonneg m v t s n) hds (by omega)
    (fees_le b h hr hC hC'.le hjt (by omega) hs hn) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace
end
