module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Probe.Measurement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Sector
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Scale
import Mathlib.Tactic.Positivity

/-! Place a separated magnetic word beside the remaining marks.
Only the number of magnetic factors enters the unit conversion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Probe

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Stress.Fixed.Construction.Response (mesh)
open Thermal.Exclusion.Detection.Mixing (Priced)
open Peak.Wall (terminal tendsto_terminal)
open Axis.Purity.Insert (Grid Column)
open Selection.Network.Eliminate.Origin.Cap.Traction (scaled_ball)
open Selection.Network.Eliminate.Origin.Cap.Traction renaming scaled → scaledTemplate
open scoped Topology

variable {u : Ultrafilter ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {hν : IsFreeBoundaryState betaChi ν} {t : ℕ → ℝ} {g : Grid hν u t}
    {X : ℕ → Observable} {m : ℕ}

open Selection.Network.Mobius.Table (monic sample sample_add sample_smul sample_zero sample_push
  place Clean clean_induction word)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {n : ℕ} {y : Point 2} {z : Config 2 m} {p : ℕ → Fin m → Site}
    {ξ τ : ℕ → Point 2 → Site} {U : Set (Point 2)} {Δ : ℝ}

def observe (g : Grid hν u t) (X : ℕ → Observable) (v : Fin m → Symbol)
    (p : ℕ → Fin m → Site) (ξ : ℕ → Point 2 → Site) (Z : Selection.Network.Mobius.Table)
    (i : ℕ) : ℝ :=
  Gap.pairing ν (g.read ξ Z i) (Transfer.group (slots ν t X v i) (p i) Finset.univ)

def approaches (u : Ultrafilter ℕ) (t : ℕ → ℝ) (p : ℕ → Fin m → Site) (z : Config 2 m) :=
  Tendsto (fun i => Stress.position (mesh (terminal (t i))) ∘ p i) u (𝓝 z)

theorem join {w : Config 2 n} {q : ℕ → Fin n → Site} (hq : approaches u t q w)
    (hp : approaches u t p z) :
    approaches u t (fun i => Fin.append (q i) (p i)) (Fin.append w z) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  cases i using Fin.addCases with
  | left i => simpa only [Function.comp_apply,Fin.append_left] using tendsto_pi_nhds.mp hq i
  | right i => simpa only [Function.comp_apply,Fin.append_right] using tendsto_pi_nhds.mp hp i

variable (g : Grid hν u t) (A : Table u ν t X) (v : Fin m → Symbol)

theorem observe_monic (p : ℕ → Fin m → Site) (ξ : ℕ → Point 2 → Site)
    (l : Fin n → Fin 2) (w : Config 2 n) (i : ℕ) :
    observe g X v p ξ (monic l w) i =
      calibration g i ^ n * product ν (slots ν t X (Fin.append (some ∘ l) v)) i
        (Fin.append (ξ i ∘ w) (p i)) := by
  rw [observe, Gap.pairing, product, Transfer.productWord, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [grid_monomial, mul_assoc, Fin.prod_univ_add]
  simp only [Transfer.group, slots, Fin.append_left, Fin.append_right, Function.comp_apply, slot]

theorem monic_limit (hP : g.Q ∈ primaryLaws ν g.F g.p) (hs : Critical.Interaction.Scales g.Q Δ)
    (hp : approaches u t p z) (l : Fin n → Fin 2) (w : Config 2 n)
    {x : Config 2 n} (hi : Function.Injective (Fin.append x z))
    (hξ : approaches u t (fun i => ξ i ∘ w) x) :
    Tendsto (observe g X v p ξ (monic l w)) u
      (𝓝 (A.H _ (Fin.append (some ∘ l) v) (Fin.append x z))) := by
  have hc := ((calibration_limit g hP hs).mono_left g.large).pow n
  have hl := hc.mul ((A.read (Fin.append (some ∘ l) v)).moving hi (join hξ hp))
  rw [one_pow, one_mul] at hl
  exact hl.congr fun i => (observe_monic g v p ξ l w i).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Probe
end
