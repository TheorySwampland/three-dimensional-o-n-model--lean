module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Pass.Offset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Channel.Response

/-! Recenter a symmetric preparation on a second plane lying
strictly between the two sources. Only a submacroscopic shift
of each source remains after extracting its new heat time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn

open Filter MeasureTheory StatisticalMechanics Critical Uniqueness
open Wall (Pair vacuum)
open Wall.Separation (fieldMeasure Window)
open Wall.Separation.Patch (Reading Valid normalizedLaw)
open Stiffness.Markov (mirror reindex)
open Boundary (centered)
open Forward.Region (zone normal)
open Collar (table)
open Recovery (location)
open scoped Topology InnerProductSpace

local notation "Spin" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Spin} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {h : Realizes ν S p u Q} {t w s a c δ : ℝ}
    {ι : Type*} {l : Filter ι} {U : Ultrafilter ι} {j : ι → ℕ}
    {X Y Z : ι → Reading} {M : ι → Pair}

open Wall.Separation.Patch.Density (behind)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)

variable {x y v : ℝ}

def Sides (l : Filter ι) (N m : ι → ℕ) (x y : ℝ) (R : ι → Pair) : Prop :=
  ∃ (A B : ι → Reading) (d : ℝ), Heat.Source l N A ∧ Heat.Source l N B ∧
    ∀ᶠ i in l, ∀ σ, centered (m i) (R i).source σ =
      d * behind ⌊x*N i⌋₊ (A i) (reindex (mirror 2 0) σ) * behind ⌊y*N i⌋₊ (B i) σ

theorem shift_reflect (d : ℤ) (σ : Spin) :
    reindex (mirror 2 0) (shift (Pi.single 2 d) σ) =
      shift (Pi.single 2 (-d)) (reindex (mirror 2 0) σ) := by
  funext x
  refine congrArg σ ?_
  change (Pi.single 2 d:Site)+mirror 2 0 x =
    mirror 2 0 ((Pi.single 2 (-d):Site)+x)
  ext i
  by_cases hi : i = 2
  · subst i
    simp [Stiffness.Markov.mirror,axisReflection,add_comm]
  simp [Stiffness.Markov.mirror,axisReflection,hi]

def remainder (u : ℕ → ℕ) (v t x δ : ℝ) (i : ℕ) : ℤ :=
  (⌊x*u i⌋₊:ℤ) - ⌊δ*u i⌋₊ + (level v u i : ℤ) - level t u i

theorem remainder_small (h : Realizes ν S p u Q) (hv : 0 < v) (ht : 0 < t)
    (hx : 0 < x) (hδ : 0 < δ) (he : x-δ+v-t = 0) :
    Tendsto (fun i => (remainder u v t x δ i:ℝ) / u i) atTop (𝓝 0) := by
  have hh := (((size_limit h hx.le).sub (size_limit h hδ.le)).add
    (level_limit h hv)).sub (level_limit h ht)
  rw [he] at hh
  refine hh.congr fun i => ?_
  dsimp only [remainder]
  rw [show (Window.mesh h i).val = (u i:ℝ)⁻¹ from rfl]
  push_cast
  rw [div_eq_inv_mul]
  ring

theorem Slots.sides (h : Realizes ν S p u Q) (hj : Tendsto j l atTop)
    (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) (hv : 0 < v) (hδ : 0 < δ)
    (h₁ : t+x = v+δ) (h₂ : t-y = v-δ)
    (hS : Slots l (u ∘ j) (level v u ∘ j) δ M) :
    Sides l (u ∘ j) (level t u ∘ j) x y M := by
  obtain ⟨A,B,d,hA,hB,he⟩ := hS
  have hn := h.strict.tendsto_atTop.comp hj
  have h₃ := (remainder_small h ht hv hx hδ (by linarith)).comp hj
  have h₄ := (remainder_small h hv ht hy hδ (by linarith)).comp hj
  refine ⟨_,_,d,hA.slide hn (v := remainder u t v x δ ∘ j) h₃,
    hB.slide hn (v := remainder u v t y δ ∘ j) h₄,?_⟩
  filter_upwards [he] with i hi σ
  let r : ℤ := (level v u (j i):ℤ)-level t u (j i)
  have hh := hi (shift (Pi.single 2 r) σ)
  dsimp only [Function.comp_apply,centered] at hh ⊢
  rw [stack,show r + -(level v u (j i):ℤ) = -(level t u (j i):ℤ) by unfold r; omega] at hh
  rw [hh,shift_reflect]
  simp only [Heat.behind_eq,Heat.slide,Function.comp_apply,stack]
  have hu : -r + -(⌊δ*u (j i)⌋₊:ℤ) =
      -(⌊x*u (j i)⌋₊:ℤ) + remainder u t v x δ (j i) := by unfold remainder r; omega
  have hl : r + -(⌊δ*u (j i)⌋₊:ℤ) =
      -(⌊y*u (j i)⌋₊:ℤ) + remainder u v t y δ (j i) := by unfold remainder r; omega
  rw [hu,hl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
