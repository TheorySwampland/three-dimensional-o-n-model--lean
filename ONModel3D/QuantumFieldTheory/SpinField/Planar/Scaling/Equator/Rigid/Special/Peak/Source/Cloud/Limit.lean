module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Transition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Along the same physical filter, the signed series of the
lattice readings converges to the analytic table tilted by the
continuum source. The radius of each of the fixed holes can be
chosen before visiting the lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point Config)
open scoped Topology ENNReal

open Peak.Wall (terminal tendsto_terminal)
open Mixed (Symbol slot Table)
open Source.Lattice (siteAt)
open Stress.Fixed (Observable)
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Critical NonGaussian
open Equator.Quiet.Profile.Insertion (Frame)

variable {m n : ℕ} {δ R M B C D β : ℝ} {F : ℕ → Frame}
    {X : ℕ → Observable} {z : ℕ → Fin m → Site} {y : Config 2 m}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {g : ℕ → Point 2 → ℝ} {f : Point 2 → ℝ}


variable (A : Table u ν (time F) X) (v : Fin m → Symbol)
    (hF : ∀ i, (F i).ν = ν) (ht : Tendsto (time F) u atTop)
    (hz : Tendsto (centers F z) u (𝓝 y)) (hf : Holes δ R M y f)
    (he : ∀ᶠ i in u, Holes δ R M (centers F z i) (g i)) (hg : tracks u g f)
    (hu : (u : Filter ℕ) ≤ atTop)

theorem Second.mono {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {w : Y → ℝ}
    (h : Second μ B w) (hb : B ≤ D) : Second μ D w :=
  ⟨h.1, h.2.1, h.2.2.trans hb⟩

theorem eventualTariff (hν : IsFreeBoundaryState betaChi ν) (hF : ∀ i, (F i).ν = ν)
    (ht : Tendsto (time F) u atTop) (hρ : ∀ᶠ i in u, 0 < (F i).ρ)
    (hx : PowerPrice u (terminal ∘ time F) X 3) (hδ : δ ∈ Ioc (0:ℝ) 1) :
    ∃ C : ℝ, ∃ B > 0, ∃ D > 0, ∃ β ∈ Ioo (1/2 : ℝ) (3/4),
      ∀ᶠ i in u, Tariff (F i) (X i) δ C B D β := by
  obtain ⟨C, hC⟩ := Equator.Quiet.Profile.Price.rate
  obtain ⟨β, hb, D, hd, hm⟩ := adaptive hν hC
  have ha : δ/128 ∈ Ioc (0:ℝ) 1 :=
    ⟨by linarith only [hδ.1], by linarith only [hδ.2]⟩
  obtain ⟨B, hB, h⟩ := fixed hν hC ht hx ha
  refine ⟨C, B, hB, D, hd, β, hb, ?_⟩
  filter_upwards [h, ht.eventually_ge_atTop 0, hρ] with i hi ht' hρ'
  exact ⟨by rwa [hF], hρ', ht', hC, by rw [hF]; exact hi, by rwa [hF]⟩

def expansion (F : Frame) (X : Observable) (v : Fin m → Symbol) (z : Fin m → Site)
    (f : Point 2 → ℝ) (R : ℝ) (n : ℕ) :=
  (∫ x, discrete F X v z f x ∂volumeBox R n) / n.factorial

include hF ht hz hf he hg hu

theorem moment_limit (hb : β ∈ Ioo (1/2 : ℝ) (3/4)) (hB : 0 < B) (hD : 0 < D)
    (h : ∀ᶠ i in u, Tariff (F i) (X i) δ C B D β) (n : ℕ) :
    Tendsto (fun i => expansion (F i) (X i) v (z i) (g i) R n) u (𝓝 (coefficient A v y f n)) := by
  rw [coefficient_eq A v hf]
  have hj := joint A v hF ht hz hg n
  refine Tendsto.div_const (converge hu (clear_open y n).measurableSet
    (ae_clear hf.injective R n) hj ?_
    ((packet_second A v hf n).mono (le_max_right
      ((B^m * amountPerLeg D β δ M ^ n)^2 * ((n : ℝ)^n * rate β R ^ n)) _))) _
  filter_upwards [he, h] with i hi hi'
  exact (discrete_second v hi' hi hB hD hb n).mono (le_max_left ..)

theorem tilt_limit (hν : IsFreeBoundaryState betaChi ν)
    (hρ : ∀ᶠ i in u, 0 < (F i).ρ) (hx : PowerPrice u (terminal ∘ time F) X 3) :
    Tendsto (fun i => ∑' n, expansion (F i) (X i) v (z i) (g i) R n) u (𝓝 (value A v y f)) := by
  obtain ⟨C, B, hB, D, hD, β, hb, h⟩ := eventualTariff hν hF ht hρ hx hf.size
  refine tendsto_tsum_of_dominated_convergence
    (ceiling_summable (B^m) (amountPerLeg D β δ M) β R)
    (moment_limit A v hF ht hz hf he hg hu hb hB hD h) ?_
  filter_upwards [he, h] with i hi hi'
  exact discrete_price v hi' hi hB hD hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
