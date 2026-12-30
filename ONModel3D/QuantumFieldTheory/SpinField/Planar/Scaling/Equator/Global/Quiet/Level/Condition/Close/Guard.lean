module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Close.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Mesh.Remote
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two input estimates at their common mesh. Quantification
over the plane patch and both fields remains inside the volume limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Close

open Critical Critical.Interaction Filter Finset MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Loop.Time.Light
open Equator.Plane (layer data block block_mono place)
open Equator.Prior.Square (flat_box)
open Equator.Prior.Volume (flat_time)
open Turn (ensemble)
open Amplitude (Mirror)
open Mesh (sample dose)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ τ R α C : ℝ} {a : ℕ → Spacing}

def Comparison (z : Collision.UnitFn) (a : Spacing) (Δ T R b α C ε : ℝ) (m n : ℕ) : Prop :=
  ∀ {A : Finset UniqueCFT.Entropy.Sweep.Site}, ∀ (ha : A ⊆ layer n),
    (∀ i ∈ A, a.val * ‖place i‖ ≤ R) →
    ∀ f g : Mirror n, 0 ≤ f.field → 0 ≤ g.field →
    f.field ≤ (C*T) • sample z a (cover Δ m) n →
    g.field ≤ (C*T) • sample z a (cover Δ m) n →
    (∀ x : ↥(box n), tube a (4*b) A x.val → f.field x = g.field x ∧
      α*T*dose z a ≤ f.field x ∧ f.field x ≤ C*T*dose z a) →
    ∀ᶠ k in atTop, Read.Align.Close (Strong.Region (block_mono (le_refl k) ha))
      (Wave.full (data (ensemble f.law)) (block k (layer n)))
      (Wave.full (data (ensemble g.law)) (block k (layer n))) (ε/2)

theorem comparison (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : Vanishing a) (hl : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 Q))
    (hs : Scales Q Δ) (hc : Conformal (Magnetic.kernel Q) Δ) {c : Spacing}
    (hn : HasFieldLimit atTop (fun j => law ν S (Collision.adjust c (probeUnit ν S p)) (a j))
      (Q.map fun ω => c.val • ω))
    (hu : Stress.UnitCovariance (Q.map fun ω => c.val • ω) Δ)
    (hd : Δ ∈ Set.Ioo (0:ℝ) (3/2)) (hτ : τ < 1) (hr : 0 < R) (hα : 0 < α) (hC : 0 ≤ C)
    (k : ℕ) :
    let z := Collision.adjust c (probeUnit ν S p)
    ∀ᶠ M : ℝ in atTop, ∀ b : ℝ, M^(-τ) ≤ b → b ≤ 1 → ∀ m : ℕ,
      ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      Comparison z (a j) Δ (M^(3-Δ)) R b α C (1/(M*b)^k) m n := by
  intro z
  obtain ⟨l,hl'⟩ := rate hτ hd.1 hC (variance Δ) k
  have h := Mesh.remote hν hS hp ha hl hs hc c hτ (show 0 < R+1 by positivity) hα hC (l*2)
  have hbox : Tendsto box atTop atTop := tendsto_atTop.mpr eventually_subset_box
  filter_upwards [hl',h] with M hM hm b hb hb' m
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hM b hb
  filter_upwards [hm b hb hb',variance_bound hν hS hn hu hd m] with j hj hj'
  filter_upwards [hbox.eventually hj,hj'] with n hn' hv
  let T := M^(3-Δ)
  let N := ⌊C*T⌋₊ + 1
  let t := 1/(M*b)^l
  have hg : Guard (a j) n R b (α*T*dose z (a j)) (C*T*dose z (a j)) (t^2) := by
    intro f A Z Y hf hA hZ hR he hY
    refine (hn' hf (flat_box hZ) (fun _ h => flat_time h) (flat_box hA) hR
      (fun i hi x hx => (he i hi x hx).2) (fun i hi x hx => (he i hi x
        (by linarith only [hx,h₂])).1) hY).trans_eq ?_
    unfold t
    rw [pow_mul,div_pow,one_pow]
  let u := sample z (a j) (cover Δ m) n
  have hu' := Mesh.sample_nonneg z (a j) (cover_window Δ m).2 n
  have hN : C*T ≤ (N:ℝ) := by
    unfold N
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have hR : (C*T) • u ≤ (N:ℝ) • u := fun i =>
    mul_le_mul_of_nonneg_right hN (hu' i)
  intro A hA hR' f g hf hg' hf' hg'' he
  have hc' := collar hg (Nat.succ_pos _) h₃ h₄ h₂ hb' hA hR' hf hg'
    (hf'.trans hR) (hg''.trans hR) (hv u hu' le_rfl) he
  filter_upwards [hc'] with d hd' X hX hX'
  exact (hd' X hX hX').trans ((le_div_iff₀' zero_lt_two).mpr h₅)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Close
end
