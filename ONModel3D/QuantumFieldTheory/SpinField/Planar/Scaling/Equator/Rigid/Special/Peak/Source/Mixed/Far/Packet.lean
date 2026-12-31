module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Pole.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Probe.Packet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Reflect the spectator word about a plane. Its prediction bound
survives reflection, and its paired value is an ordinary plane inner product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Far

open Filter MeasureTheory Set Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open QFTInfra.CFT (axis)
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Peak.Wall (terminal tendsto_terminal)
open Thermal.Exclusion.Detection
open Thermal.Exclusion.Detection.Mixing (Priced)
open Thermal.Exclusion.Delete.Exterior (radius_limit time_order)
open Insertion (axisSite axisPoint)
open Selection.Threshold (Fiber)
open Peak.Wall.Width (Reading)
open Axis.Purity.Insert (Grid Column)
open Selection.Network.Eliminate.Origin.Cap.Traction (Mark)
open scoped Topology InnerProductSpace

variable {u : Ultrafilter ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {hν : IsFreeBoundaryState betaChi ν} {t : ℕ → ℝ} {g : Grid hν u t}
    {X : ℕ → Observable} {m : ℕ} {z : Config 2 m} {p : ℕ → Fin m → Site}
    {P : Fiber} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (E : Radial.Forecast.Experiment u P H) {Y Z : ℕ → Observable} {x y : H} {a b B : ℝ}
    {r q : ℕ → ℕ}


open StatisticalMechanics
open QFTInfra.Lattice.MaximalCorrelation (axisReflection signedPermutation)
open QFTInfra.LatticeMaximalCorrelation renaming translate → shiftSpin

def distant (ν : ProbabilityMeasure (SpinConfiguration 2)) (t : ℕ → ℝ)
    (X : ℕ → Observable) (v : Fin m → Symbol) (p : ℕ → Fin m → Site) (i : ℕ) :=
  Flux.Pole.flip (Probe.pack ν t X v p i)

def placed (p : ℕ → Fin m → Site) (q : ℕ → ℕ) (i : ℕ) (j : Fin m) : Site :=
  axisSite (q i) + p i j

variable (v : Fin m → Symbol)

theorem price (hν : IsFreeBoundaryState betaChi ν) (ht : Tendsto t u atTop)
    (hx : Scalar u t X) (hp : Probe.approaches u t p z)
    (hz : Function.Injective z) (h : ∀ i, ‖z i‖ < 1/128) :
    ∃ B > 0, Priced ↑u (fun i => ⌊(1/128:ℝ) * terminal (t i)⌋₊) (distant ν t X v p) B := by
  obtain ⟨B,hB,hc⟩ := Probe.pack_price v hν ht hx hp hz (by norm_num : (0:ℝ) < 1/128) h
  refine ⟨B,hB,?_⟩
  filter_upwards [hc] with i hi
  refine ⟨hi.1.reindex _,Flux.Pole.flip_depends hi.2.1,?_⟩
  exact (prediction_signedPermutation (Probe.pack ν t X v p i) _ (Equiv.refl _) (fun j => decide (j ≠ 2))).trans_le hi.2.2

theorem unfold_distant (p : ℕ → Fin m → Site) (q : ℕ → ℕ) (i : ℕ)
    (σ : SpinConfiguration 2) :
    distant ν t X v p i (σ ∘ axisReflection 2 (2*(q i:ℤ))) =
      Probe.pack ν t X v (placed p q) i σ := by
  have he : axisReflection 2 (2*(q i:ℤ)) ∘
      signedPermutation (Equiv.refl _) (Stress.direction ∘ fun j => decide (j ≠ 2)) =
      (axisSite (q i) + ·) := by
    funext x j
    by_cases hj : j = 2
    · subst j
      simp [axisReflection,signedPermutation,Stress.direction,axisSite]
    simp [axisReflection,signedPermutation,Stress.direction,axisSite,hj]
  simp only [distant,Flux.Pole.flip,Function.comp_assoc,he,Probe.pack,Transfer.group,placed]
  refine Finset.prod_congr rfl fun j _ => congrArg _ (funext fun x => ?_)
  simp [QFTInfra.LatticeMaximalCorrelation.translate,add_assoc]

theorem pairing (hν : IsFreeBoundaryState betaChi ν)
    (hr : Tendsto (fun i => (r i:ℝ)/E.N i) u (𝓝 b)) (hc : Priced ↑u r Z B)
    (hb : b < a) (ha : 1/128 < a)
    {l : ℕ → ℕ} {L : ℝ} (hl : Tendsto (fun i => (l i:ℝ)/E.N i) u (𝓝 (1/128)))
    (hd : Priced ↑u l (distant ν t X v p) L)
    (hx : Reading E.C E.N E.j Z a x)
    (hy : Reading E.C E.N E.j (distant ν t X v p) a y)
    (hq : Tendsto (fun i => (q i:ℝ)/E.N i) u (𝓝 a)) :
    Tendsto (fun i => Gap.pairing ν (Z i) (Probe.pack ν t X v (placed p q) i)) u
      (𝓝 (⟪x,y⟫_ℂ).re) := by
  refine (reading_pair hx hy hq).congr' ?_
  filter_upwards [hc,hd,(time_order E.planes.top hr hq hb).1,
    (time_order E.planes.top hl hq ha).1] with i h₁ h₂ h₃ h₄
  rw [← Flux.Pole.mirror hν h₁.1 h₂.1 (dependsOn_box_mono h₃.le h₁.2.1)
    (dependsOn_box_mono h₄.le h₂.2.1)]
  exact congrArg (Gap.pairing ν (Z i)) (funext (unfold_distant v p q i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Far
end
