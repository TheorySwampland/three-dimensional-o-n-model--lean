module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Measure.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Measure.Dominated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Envelope.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Envelope.Scaled

/-! The matching envelope yields a two-copy angular source for every normalized dipole limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Scale

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry Stress.Insertion.Radial
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row gibbsAverage)
open Dose.Leg (Geometry Magnetic)
open scoped Topology InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ e h d γ : ℝ}


open Uniqueness.Rank.Radial.Angular
open Stress.Shear.Net.Quadrature (tile)
open Stress.Insertion.Radial.Buffer (mass_nonneg)
open NonGaussian.Bridge.Arm (readCharge)
open Infrared.Moving (pairer pairer_apply)
open Infrared.Moving.Copy (center_eq sign_test)
open Dose.Neutral.Dipole (vacuum emptyWord)

variable (m : Scale S Q Δ) (r : Bond.Radial Q Δ μ) (hd : RadialData r e)
    {n : ℕ} {l : ℕ → Observable → ℝ} {x : Magnetic r.K Δ}
    {a b : ℕ → Site} {N : ℕ → ℝ}

open Response (domain major)

variable (hp : ∀ i, 0 < readCharge (m.law i) (dipole (a i) (b i)))
    (hl : AtCentre m.u m.β (fun i => response (m.law i) (a i) (b i) (N i)))

include hd hp hl

theorem mode_bound {D : Set (Point 2)} (hD : IsCompact D)
    (hd' : ∀ z ∈ D, z ≠ 0 ∧ radius z < 1) (q : Fin n → Bool) :
    ∃ H : Config 2 n → ℝ, MemLp H 2 (domain D n) ∧ ∀ᶠ i in atTop, ∀ᵐ z ∂domain D n,
      |(m.data r a b N).mean i ((m.probe r i).mode q z)| ≤ H z ∧
      |(m.data r a b N).read i ((m.probe r i).mode q z)| ≤ H z := by
  obtain ⟨α,C,hα,hα',hC,hc⟩ := m.scaled_pair r hd
  obtain ⟨M,hM,hm⟩ := mass_bound hD hd' Δ
  obtain ⟨A,hA,ha⟩ := hl.power m.pos
  let B := A * ((5:ℕ):ℝ)^(95/32:ℝ)
  have hB : 0 < B := by unfold B; positivity
  let H := fun z => M^n * ((1+B) * major α C q z)
  refine ⟨H,((Response.major_mem hD hα hα' C q).const_mul (1+B)).const_mul (M^n),?_⟩
  filter_upwards [hc,m.site_box,ha 5 (by decide)] with i hi hs hf
  filter_upwards [Infrared.Moving.Kelvin.Mean.distinct hD n] with z hz
  have hu := m.unit_pos r i
  have hR : 2*(2*m.u i)+1 ≤ 5*m.u i := by have := m.pos i; omega
  have ht := Envelope.columns (m.rows i) hu.le hR hC.le hB.le hf z (m.sites i z)
    (fun j => hs (z j) (hd' _ (hz.2 j)).2)
    (fun j k hj => hi (z j) (z k) (hz.1.ne hj)) q
  have hP : 0 ≤ ∏ j, Buffer.mass Δ (z j) :=
    Finset.prod_nonneg fun _ _ => mass_nonneg ..
  have hQ : (∏ j, Buffer.mass Δ (z j)) ≤ M^n := by
    rw [← Fin.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => mass_nonneg ..) fun j _ => hm _ (hz.2 j)
  have step {Y L : ℝ} (hy : m.unit r i^n * |Y| ≤ L * major α C q z)
      (hL : L ≤ 1+B) : |(∏ j, Buffer.mass Δ (z j)) * (m.unit r i^n * Y)| ≤ H z := by
    rw [abs_mul,abs_mul,abs_of_nonneg hP,abs_of_nonneg (pow_nonneg hu.le n)]
    exact mul_le_mul hQ (hy.trans (mul_le_mul_of_nonneg_right hL
      (Response.major_nonneg α hC.le q z))) (by positivity) (by positivity)
  change |(m.data r a b N).mean i (((m.data r a b N).probe i).mode q z)| ≤ _ ∧
    |(m.data r a b N).read i (((m.data r a b N).probe i).mode q z)| ≤ _
  rw [mode_mean,mode_read _ _ hp]
  exact ⟨step (L := 1) (by rw [one_mul]; exact ht.1) (le_add_of_nonneg_right hB.le),
    step ht.2 (le_add_of_nonneg_left zero_le_one)⟩

theorem source (hN : ∀ i, 0 < N i)
    (hx : m.Limit r (fun i => response (m.law i) (a i) (b i) (N i)) x) :
    Response.Source atTop (m.data r a b N) x := by
  refine ⟨m.data_split r,.of_forall (m.data_sign r hN hp),?_,?_⟩
  · intro D hD hd' n q
    obtain ⟨_,hH,hb⟩ := m.mode_bound r hd hp hl hD hd' q
    exact (m.dominated_mode r hd hD hd' (m.data r a b N).mean q
      (fun _ hz => m.mean_limit r hd a b N q hz) hH
      (hb.mono fun _ hi => hi.mono fun _ hz => hz.1)).1
  intro D hD hd' n q
  obtain ⟨_,hH,hb⟩ := m.mode_bound r hd hp hl hD hd' q
  exact (m.dominated_mode r hd hD hd' (m.data r a b N).read q
    (fun _ hz => m.response_limit r hp hl hx q hz) hH
    (hb.mono fun _ hi => hi.mono fun _ hz => hz.2)).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Scale
