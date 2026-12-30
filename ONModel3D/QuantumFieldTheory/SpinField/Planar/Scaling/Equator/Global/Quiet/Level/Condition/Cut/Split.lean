module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Cut.Markov
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Turn.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Half
import Mathlib.Tactic.Ring

/-! Split a finite Boltzmann weight at a set of sites meeting every
bond out of an interior region. The same calculation applies to the
full graph and to a half graph with shared boundary bonds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Cut

open MeasureTheory Finset StatisticalMechanics
open PhaseDiagram.XY.Current (internalBonds mem_internal)
open LayerBridge.Exterior (read)
open NonGaussian (betaChi)
open Equator.Prior (Adjacent)
open Equator.Prior.Volume (Config bond continuous_bond)
open Turn (action_read tilted)

variable {Λ C T P Q : Finset Site} {E : Finset (Site × Fin 3)}
    {J : Site × Fin 3 → ℝ} {b : Site → ℝ} {F : Config → ℝ} {Z : ℝ}

def part (E : Finset (Site × Fin 3)) (J : Site × Fin 3 → ℝ) (Λ : Finset Site)
    (b : Site → ℝ) (σ : Config) :=
  Real.exp ((∑ e ∈ E, J e * bond σ e) + ∑ i ∈ Λ, b i * (σ i).val 0)

theorem continuous_part (E J Λ b) : Continuous (part E J Λ b) :=
  Real.continuous_exp.comp ((continuous_finsetSum _ fun e _ => continuous_const.mul
    (continuous_bond e)).add (continuous_finsetSum _ fun i _ => continuous_const.mul
      (ExternalField.Decay.continuous_coord i 0)))

theorem part_depends {D : Set Site} (he : ∀ e ∈ E, J e ≠ 0 → e.1 ∈ D ∧ target e ∈ D)
    (hb : ∀ i ∈ Λ, b i ≠ 0 → i ∈ D) : DependsOn (part E J Λ b) D := by
  intro σ τ h
  apply congrArg Real.exp
  refine congrArg₂ (· + ·) (sum_congr rfl fun e h' => ?_) (sum_congr rfl fun i hi => ?_)
  · by_cases hz : J e = 0
    · rw [hz,zero_mul,zero_mul]
    rw [bond,bond,h _ (he e h' hz).1,h _ (he e h' hz).2]
  by_cases hz : b i = 0
  · rw [hz,zero_mul,zero_mul]
  rw [h i (hb i hi hz)]

theorem factors (hZ : 0 < Z) (h : ∀ σ, F σ = part E J Λ b σ / Z)
    (ht : ∀ e ∈ E, J e ≠ 0 → e.1 ∈ C ∨ target e ∈ C → e.1 ∈ C ∪ T ∧ target e ∈ C ∪ T) :
    Nonempty (Factors F C T) := by
  let p (e : Site × Fin 3) := e.1 ∈ C ∨ target e ∈ C
  let A := E.filter p
  let B := E.filter fun e => ¬ p e
  let U := Λ.filter (· ∈ C)
  let V := Λ.filter (· ∉ C)
  have hl : DependsOn (part A J U b) (↑(C ∪ T) : Set Site) :=
    part_depends (fun e he h₀ => ht e (mem_filter.mp he).1 h₀ (mem_filter.mp he).2)
      fun _ hi _ => mem_union_left _ (mem_filter.mp hi).2
  have hr : DependsOn (part B J V b) (C : Set Site)ᶜ :=
    part_depends (fun _ he _ => not_or.mp (mem_filter.mp he).2) fun _ hi _ => (mem_filter.mp hi).2
  refine ⟨⟨fun σ => part A J U b σ / Z,part B J V b,(continuous_part ..).div_const _,
    continuous_part ..,fun _ => div_pos (Real.exp_pos _) hZ,fun _ => Real.exp_pos _,
    fun _ _ h => congrArg (· / Z) (hl h),hr,fun σ => ?_⟩⟩
  rw [h,div_mul_eq_mul_div,part,part,part,← Real.exp_add,add_add_add_comm]
  unfold A B U V
  rw [sum_filter_add_sum_filter_not,sum_filter_add_sum_filter_not]

def extend (f : ↥Λ → ℝ) (i : Site) := if h : i ∈ Λ then f ⟨i,h⟩ else 0

theorem tilted_part (f : ↥Λ → ℝ) (σ : Config) :
    (tilted f).f σ = part (internalBonds Λ) (fun _ => betaChi) Λ (extend f) σ /
      LeeYang.partition (Current.Twist.action Λ f) := by
  have he : (fun i : ↥Λ => extend f i.val) = f := funext fun i => by simp [extend,i.property]
  have h := action_read Λ (extend f) σ
  rw [he] at h
  simp only [tilted,h]
  rfl

theorem tilted_split (f : ↥Λ → ℝ)
    (ht : ∀ x ∈ C, ∀ y ∈ Λ, Adjacent x y → y ∈ C ∪ T) :
    Nonempty (Factors (tilted f).f C T) := by
  refine factors (LeeYang.partition_pos (Current.Twist.continuous_action f)) (tilted_part f)
    fun e he _ hh => ?_
  obtain ⟨hx,hy⟩ := mem_internal.mp he
  rcases hh with h|h
  · exact ⟨mem_union_left _ h,ht _ h _ hy ⟨e.2,Or.inl rfl⟩⟩
  exact ⟨ht _ h _ hx ⟨e.2,Or.inr rfl⟩,mem_union_left _ h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Cut
end
