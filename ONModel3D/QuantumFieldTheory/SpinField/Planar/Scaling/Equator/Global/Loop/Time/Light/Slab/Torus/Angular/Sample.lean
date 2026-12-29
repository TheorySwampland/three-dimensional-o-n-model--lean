module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Torus.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Period

/-! Any representative that preserves the recorded digits and converges
to each spin gives pointwise convergence of the actual quantum readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Torus

open Filter Set StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Plane (Bit digit word place)
open Equator.Plane.Bridge (Row hit hit_iff)
open Recovery.Plane.Sheet.Mirror (Gate reflection)
open Recovery.Plane.Sheet.Mirror.Block (value)
open scoped Topology BigOperators

local notation "timeShift" => Recovery.Plane.Sheet.Mirror.Time.translate

variable {T : Type} [AddCommGroup T]
  (F : ∀ n, Angular.Bits n → Spin 2) (p : Site →+ T)

def sample (n : ℕ) (η : PeriodicConfig 2 T) : SpinConfiguration 2 :=
  extendPeriod p (F n ∘ Angular.record n η)

theorem sample_tendsto (ht : ∀ x, Tendsto (fun n => F n (Angular.read n x)) atTop (𝓝 x))
    (η : PeriodicConfig 2 T) : Tendsto (fun n => sample F p n η) atTop (𝓝 (extendPeriod p η)) :=
  ((continuous_extendPeriod 2 p).tendsto η).comp (tendsto_pi_nhds.mpr fun j => ht (η j))

theorem sample_hit_eventually (hF : ∀ n u, Angular.read n (F n u) = u)
    {s : Finset Bit} (x : Row s) (a : Site) (η : PeriodicConfig 2 T) :
    ∀ᶠ n : ℕ in atTop, (shift a (sample F p n η) ∈ hit x ↔ shift a (extendPeriod p η) ∈ hit x) := by
  have he : ∀ᶠ n : ℕ in atTop, ∀ i : ↥s,
      word (shift a (sample F p n η)) i = word (shift a (extendPeriod p η)) i := by
    apply eventually_all.mpr
    intro i
    filter_upwards [eventually_gt_atTop i.val.2] with n hn
    let z := η (p (a+place i.val.1))
    exact congrFun (hF n (Angular.read n z)) ⟨i.val.2,hn⟩
  filter_upwards [he] with n hn
  simp only [hit_iff,hn]

theorem sample_gate_tendsto (hF : ∀ n u, Angular.read n (F n u) = u)
    (ht : ∀ x, Tendsto (fun n => F n (Angular.read n x)) atTop (𝓝 x))
    {s : Finset Bit} {x y : Row s} (B : Gate x y) (t : ℤ) (η : PeriodicConfig 2 T) :
    Tendsto (fun n => timeShift t (value B) (sample F p n η)) atTop
      (𝓝 (timeShift t (value B) (extendPeriod p η))) := by
  let a : Site := Pi.single 0 t
  let G : SpinConfiguration 2 → ℂ := fun σ => B.factor (reflection 0 0 σ)
  have hG : Continuous G := Complex.continuous_ofReal.comp
    (B.continuous_factor.comp (continuous_reflection 0 0))
  have h := ((hG.comp (continuous_shift a)).tendsto _).comp (sample_tendsto F p ht η)
  have he := sample_hit_eventually F p hF x a η
  change Tendsto (fun n => (hit x).indicator G (shift a (sample F p n η))) atTop
    (𝓝 ((hit x).indicator G (shift a (extendPeriod p η))))
  by_cases hx : shift a (extendPeriod p η) ∈ hit x
  · rw [indicator_of_mem hx]
    exact h.congr' (he.mono fun _ hn => (indicator_of_mem (hn.mpr hx) _).symm)
  · rw [indicator_of_notMem hx]
    exact tendsto_const_nhds.congr' (he.mono fun _ hn => (indicator_of_notMem (mt hn.mp hx) _).symm)

theorem sample_word_tendsto (hF : ∀ n u, Angular.read n (F n u) = u)
    (ht : ∀ x, Tendsto (fun n => F n (Angular.read n x)) atTop (𝓝 x))
    {α : Type*} (S : Finset α) (b : α → Finset Bit) (x y : ∀ j, Row (b j))
    (A : ∀ j, Gate (x j) (y j)) (t : α → ℤ) (η : PeriodicConfig 2 T) :
    Tendsto (fun n => ∏ j ∈ S, timeShift (t j) (value (A j)) (sample F p n η)) atTop
      (𝓝 (∏ j ∈ S, timeShift (t j) (value (A j)) (extendPeriod p η))) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using tendsto_const_nhds (x := (1:ℂ))
  | insert j S hj ih =>
    simp only [Finset.prod_insert hj]
    exact (sample_gate_tendsto F p hF ht (A j) (t j) η).mul ih

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Torus
end
