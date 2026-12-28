module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Mark.Approx
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Mark.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Region
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Window.Point
import Mathlib.Tactic.Linarith

/-! A collar comparison leaves at least half of the free two-point
function between two sites of the same clean tile. The distant
estimate on that tile uses no lower bound at the changed endpoint. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain

open MeasureTheory NonGaussian Bridge Bridge.Prediction
open Relative.Weak (State)
open Height.Local (corner block_in)
open Relative.Probe (frame)
open NearLeg (width)
open StatisticalMechanics.PhaseDiagram

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {δ M ρ : ℝ}
    {R B i n : ℕ} {x y z : Site}

namespace Mark

variable {I E : Type} [Fintype I] [Fintype E] {g : Bridge.Graph I E}
    {q r : I → ℝ} {P : Site → I} {Z : Finset Site}

/-- Only finitely many bonds in the collar enter the comparison.
The start of the residual bridge may be outside the chart. -/
theorem lower (hν : IsFreeBoundaryState betaChi ν) (hB : Displace.Collar B)
    (hc : Displace.Comparison g q P Label.critical Z) (hR : 0 < R)
    (hz : region z (B*R) ⊆ Z) (hn : 0 ≤ r) (hu : r ≤ q)
    (hr : ∀ w ∈ region z (B*R), r (P w) = 1)
    (hx : x ∈ region z R) (hy : y ∈ region z R) :
    twoPoint ν (x-y)/2 ≤ response g r (P x) (P y) := by
  rw [StatisticalMechanics.free_unique hν Threshold.free_at_chi]
  have h₁ := Nat.mul_le_mul_right R hB.1
  have he := hc z _ R (by omega) hz r hn hu hr x (region_mono _ (by omega) hx)
    y (region_mono _ (by omega) hy)
  have e := Threshold.twoPoint_neg Threshold.free_at_chi (y-x)
  rw [neg_sub] at e
  rw [e]
  have h₂ := hB.2 Label.critical R hR
  have h₃ := (Critical.Drop.Regular.axial_antitone
    (Scaling.Thermal.Length.Return.Active.band Label.critical).regular
    (by omega : 6*R ≤ 18*R)).trans
    (inner_lower Threshold.free_at_chi (mem_region.mp hx) (mem_region.mp hy))
  change twoPoint (XY.freeState betaChi) (y-x) ≤
    response g r (P x) (P y) + 12 * Critical.Drop.axial (XY.freeState betaChi) (B*R) at he
  change 24 * Critical.Drop.axial (XY.freeState betaChi) (B*R) ≤
    Critical.Drop.axial (XY.freeState betaChi) (18*R) at h₂
  change Critical.Drop.axial (XY.freeState betaChi) (18*R) ≤
    twoPoint (XY.freeState betaChi) (y-x) at h₃
  linarith only [he, h₂, h₃]

variable [DecidableEq I]

theorem mark_mass (hq : 0 ≤ q) (hu : q ≤ 1) (a b : I)
    {f : Site → I} {w t : Site} (ha : f w = a) (hb : f t = b)
    (hi : Set.InjOn P Z) (he : ∀ x ∈ Z, f x = P x)
    (hs : ∀ x ∈ Z, q (P x) = 1)
    (h : ∑ x ∈ Z, Real.sqrt (q a) * (State.ofGraph g q f).visit x w t ≤
      M * width ν ρ i * Relative.mass (Relative.family g q a f) Z) :
    Trial.markMass g q a {b} (Z.image P) ≤
      M/2 * width ν ρ i * ∑ y ∈ Z.image P, response g q a y := by
  rw [mass_image g hq a he hi] at h
  simp only [Trial.markMass, Finset.sum_singleton, Finset.sum_image hi]
  rw [← Finset.sum_div]
  have he' : ∑ x ∈ Z, pairResponse g q a b (P x) ≤
      ∑ x ∈ Z, Real.sqrt (q a) * (State.ofGraph g q f).visit x w t := by
    refine Finset.sum_le_sum fun x hx => ?_
    rw [← he x hx]
    exact pair_le g hu ha hb ((congrArg q (he x hx)).trans (hs x hx))
  rw [Finset.sum_image hi] at h
  exact (div_le_div_of_nonneg_right (he'.trans h) zero_le_two).trans_eq (by ring)

end Mark

namespace Layer

variable {p : Layer} {S : Arrival}

/-- A block corner is in the same chart as the old endpoint. The
comparison uses the actual residual radii. -/
theorem Inner.local_interior (h : p.Inner S) (hν : IsFreeBoundaryState betaChi ν)
    (hB : Displace.Collar B)
    (hc : Displace.Comparison S.graph S.q S.P Label.critical (frame S.o p.s.v))
    (hu : Weak.Strong ν (State.ofGraph S.graph 1 S.P) (frame S.o p.s.v) δ)
    (hz : region z (B*2^n) ⊆ frame p.anchor p.s.v)
    {r : S.I → ℝ} (hn : 0 ≤ r) (hr : r ≤ S.q)
    (hclean : ∀ w ∈ region z (B*2^n), r (S.P w) = 1) :
    Weak.Interior ν (State.ofGraph S.graph r S.P) (Relative.block (corner n z) n) δ := by
  have ht : Relative.block (corner n z) n ⊆ region z (B*2^n) :=
    (block_in z n).trans (region_mono _ (Nat.le_mul_of_pos_left _ (by have := hB.1; omega)))
  have hz' : region z (B*2^n) ⊆ frame S.o p.s.v := by rwa [h.1]
  refine Mark.interior_of_lower ((Mark.weaken_approx hu (hr.trans h.2.upper)).restrict (ht.trans hz'))
    (fun x hx => hclean _ (ht hx)) ?_
  exact fun _ hx _ hy => Mark.lower hν hB hc (by positivity) hz' hn hr hclean
    (block_in _ _ hx) (block_in _ _ hy)

/-- The tolerance is chosen at the parent depth and applies to
every subsequent residual graph and every earlier tile. -/
theorem Inner.rate_of_distant (h : p.Inner S) (hν : IsFreeBoundaryState betaChi ν)
    (hB : Displace.Collar B) (hv : p.s.v ≤ n)
    (hc : Displace.Comparison S.graph S.q S.P Label.critical (frame S.o p.s.v))
    (hu : Weak.Strong ν (State.ofGraph S.graph 1 S.P) (frame S.o p.s.v) δ)
    (hd : ∀ {Ω : Type} [MeasurableSpace Ω] {F : Relative.Clock Ω} {μ : Site → Measure Ω}
      [∀ t, IsFiniteMeasure (μ t)] {J A w a}, Relative.Flow F μ J A w a → Weak.Interior ν J A δ →
      ∀ {o i}, i ≤ n → Relative.block o i ⊆ A → ∀ t,
      (∀ x ∈ Relative.block o i, (2:ℝ)^i ≤ dist t x) →
      (∀ x ∈ Relative.block o i, J.pair x t ≤ twoPoint ν (x-t) + δ) →
      (∀ x ∈ Relative.block o i, ∀ z ∈ Relative.block o i, J.visit x t z ≤ Bridge.fourPoint ν x x t z + δ) →
      ∑ x ∈ Relative.block o i, a * J.visit x w t ≤
        M * width ν ρ i * Relative.mass μ (Relative.block o i)) :
    p.Rate S ν ρ (M/2) B := by
  intro i hi y hy r hn hr hs d hmem hdist a
  let D := Relative.block (corner i y) i
  let A := frame p.anchor p.s.v
  have ht : D ⊆ region y (B*2^i) :=
    (block_in y i).trans (region_mono _ (Nat.le_mul_of_pos_left _ (by have := hB.1; omega)))
  have hD : D ⊆ A := ht.trans hy
  have hda : S.loc d ∈ A := h.panel.mp hmem
  have hh := hr.trans h.2.upper
  obtain ⟨f, w, ha, he⟩ := Mark.extend S.P A a
  have eq (x : Site) (hx : x ∈ D) := he x (hD hx)
  have hinj : Set.InjOn S.P (↑D : Set Site) := fun x hx z hz h' =>
    (h.right (hD hx)).symm.trans ((congrArg S.loc h').trans (h.right (hD hz)))
  have hclock (x : Site) (hx : x ∈ D) : r (S.P x) = 1 := hs x (ht hx)
  have hflow := Relative.flow S.graph hn hh (A := D) S.loc
    (fun x hx => (congrArg S.loc (eq x hx)).trans (h.right (hD hx))) ha
    (fun x hx => (congrArg r (eq x hx)).trans (hclock x hx))
  have hinner := Mark.interior_approx S.graph eq (h.local_interior hν hB hc hu hy hn hr hs)
  have hstrong := Mark.weaken_approx hu hh
  rw [h.1] at hstrong
  have hfull := Mark.strong_approx S.graph he hstrong
  let _ : ∀ t, IsFiniteMeasure (Relative.family S.graph r a f t) :=
    fun _ => Marked.law_finite _ _ _ hn
  refine Mark.mark_mass hn hh a d ha ((he _ hda).trans (h.left hmem)) hinj eq hclock ?_
  exact hd hflow hinner (hi.trans hv) (Finset.Subset.refl D) (S.loc d) hdist
    (fun x hx => hfull.pair _ (hD hx) _ hda)
    (fun x hx z hz => hfull.visit _ (hD hx) _ hda _ (hD hz))

/-- The same coefficient applies at every parent depth. The requested
accuracy of the local comparisons may depend on the depth bound. -/
theorem rate (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hr : ρ < 3)
    (hB : Displace.Collar B) :
    ∃ M > (0 : ℝ), ∀ v : ℕ, ∃ δ > (0 : ℝ), ∀ (p : Layer) (S : Arrival), p.s.v ≤ v →
      p.Inner S → Displace.Comparison S.graph S.q S.P Label.critical (frame S.o p.s.v) →
      Weak.Strong ν (State.ofGraph S.graph 1 S.P) (frame S.o p.s.v) δ →
      p.Rate S ν ρ M B := by
  obtain ⟨C, hC, hh⟩ := Weak.distant hν hρ hr
  refine ⟨C/2, half_pos hC, ?_⟩
  intro v
  obtain ⟨δ, hδ, h⟩ := hh v
  exact ⟨δ, hδ, fun _ _ hv hs hc hu => hs.rate_of_distant hν hB hv hc hu h⟩

end Layer
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain
