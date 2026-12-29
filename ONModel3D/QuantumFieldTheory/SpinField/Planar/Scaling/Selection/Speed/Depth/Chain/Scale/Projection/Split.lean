module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Flow.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Private.Center

/-! Subtract a translated signed row from the actual velocity in
every child. The row itself may be projected to the child wall
before the parent update and before the terminal word test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection

open Critical MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Recovery.Layer.Band (Tree)
open Recovery.Layer.Band.Tree (combine one child)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Stress.Fixed (Observable shift_dependsOn)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p ψ : RealTest}
    {c : Spacing} {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {L m n : ℕ} {b : Law A} {e : Tag.Gain} {freq : ℝ}
open NonGaussian (betaChi)
open Thermal.Exclusion.Wall.Prediction (Pin)
open Gain.Private (wall output differential rows)

variable {l N : ℕ} {P : Sensor A 0 l} {K : Site → Word A m → Law A}
    {V : Ω → Site → A → ℝ} {U W : Ω → A → ℝ}

def difference (l : ℕ) (V : Ω → Site → A → ℝ) (U : Ω → A → ℝ) (σ : Ω) (i : Site) (a : A) :=
  V σ i a - U (StatisticalMechanics.shift (Block.center 0 l i) σ) a

def remainder (K : Site → Word A m → Law A) (P : Sensor A 0 l)
    (V : Ω → Site → A → ℝ) (U : Ω → A → ℝ) (σ : Ω) (a : A) :=
  ∑ j : ↥(box m), ∑ b, difference l V U σ j.val b * factor K P j b a σ

def outside (ν : ProbabilityMeasure Ω) (P : Sensor A 0 l)
    (V : Ω → Site → A → ℝ) (U : Ω → A → ℝ) (v : Word A N) :=
  ∫ σ, ∑ i, tail P v i σ * difference l V U σ i.val (v i) ∂ν.toMeasure

omit [Fintype A] in
theorem wall_sub (l : ℕ) (hu : ∀ a, Continuous fun σ => U σ a)
    (hw : ∀ a, Continuous fun σ => W σ a) :
    wall l U - wall l W = wall l (U-W) := by
  funext σ a
  exact (integral_sub ((hu a).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hw a).integrable_of_hasCompactSupport (.of_compactSpace _))).symm

theorem remainder_eq (K : Site → Word A m → Law A) (P : Sensor A 0 l)
    (V : Ω → Site → A → ℝ) (U : Ω → A → ℝ) (σ : Ω) (a : A) :
    differential (Noise.laws P m 0 σ) (fun j => V σ (Tree.child m 0 j))
      (fun y => (K 0 y).mass a) - output m K P U σ a = remainder K P V U σ a := by
  simp only [differential,output,rows,Tree.child,smul_zero,zero_add,remainder,difference,
    factor,sub_mul,Finset.sum_sub_distrib]

theorem terminal {H : ℝ} (hν : IsFreeBoundaryState betaChi ν) (hH : 0 < H) (hp : Pin H)
    (hl : 1 ≤ l) (hP : ∀ i a, Continuous fun σ => (P.read σ i).mass a)
    (hv : ∀ i a, Continuous fun σ => V σ i a) (hu : ∀ a, Continuous fun σ => U σ a)
    (hs : ∀ a, DependsOn (fun σ => U σ a) (box l : Set Site)) (v : Word A N) :
    |∫ σ, Flow.slope (P.read σ) (V σ) v ∂ν.toMeasure| ≤
      (box N).card * H * Gain.size l (wall l U) + |outside ν P V U v| := by
  let F (σ : Ω) := Flow.slope (P.read σ) (V σ) v
  let G (σ : Ω) := ∑ i, tail P v i σ *
    U (StatisticalMechanics.shift (Block.center 0 l i.val) σ) (v i)
  have hf : Continuous F := continuous_finsetSum _ fun i _ =>
    (tail_continuous hP v i).mul (hv i.val (v i))
  have hg : Continuous G := continuous_finsetSum _ fun i _ =>
    (tail_continuous hP v i).mul ((hu (v i)).comp (continuous_shift _))
  have ho : outside ν P V U v =
      (∫ σ, F σ ∂ν.toMeasure) - (∫ σ, G σ ∂ν.toMeasure) := by
    rw [← integral_sub (hf.integrable_of_hasCompactSupport (.of_compactSpace _))
      (hg.integrable_of_hasCompactSupport (.of_compactSpace _))]
    simp only [F,G,outside,difference,mul_sub,Finset.sum_sub_distrib,Flow.slope,tail]
  have hb := terminal_bound hν hH hp (Gain.Private.wall_continuous hu)
    (Gain.Private.wall_support hl hu hs) P hP v
  rw [terminal_exchange hν hP v hu] at hb
  rw [ho]
  have hi := abs_sub_le (∫ σ, F σ ∂ν.toMeasure) (∫ σ, G σ ∂ν.toMeasure) 0
  rw [sub_zero,sub_zero,add_comm] at hi
  exact hi.trans (add_le_add hb le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection
end
