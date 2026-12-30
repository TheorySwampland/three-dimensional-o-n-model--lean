module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Cut.Sheet
import all ONModel3D.StatisticalMechanics.FiniteDLR
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Cutting a box along a sheet. The logarithm of its partition function
is the sum of those of the two parts, a reading of the sheet alone, and
the information between the sheet and the faces of the box. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

open MeasureTheory Finset StatisticalMechanics NonGaussian
open LayerBridge.Exterior (read)
open LayerBridge.Surface (InRegion inRegion_of_gibbs)
open Stress.Fixed.Construction.Displacement.Report.Layer (density continuous_log_density density_pos)
open Chain.Scale.Report.Gain.Carrier (logZ cuboid)
open scoped InnerProductSpace
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {s : ℕ} {t : Fin 3} {a b τ : ℤ} {x : Site} {u v : Bool}

/-- Product of the two spins of a bond. -/
@[expose] noncomputable def coupling (e : Site × Fin 3) : C(Ω,ℝ) :=
  ⟨fun σ => ⟪(σ e.1).val,(σ (e.1 + Pi.single e.2 1)).val⟫_ℝ,
    (continuous_subtypeVal.comp (continuous_apply _)).inner (continuous_subtypeVal.comp (continuous_apply _))⟩

private theorem log_density (V : Finset Site) (σ : Ω) :
    Real.log (density V σ) = betaChi * (∑ e ∈ incidentBonds V, coupling e σ) - logZ V σ := by
  have he (x : Site) : field V (fun x => (σ x).val) (read V σ) x = (σ x).val := by
    by_cases hx : x ∈ V
    · simp only [field,dite_eq_left hx]
      rfl
    · simp only [field,dite_eq_right hx]
  have hw : weight betaChi V (fun x => (σ x).val) (read V σ) =
      Real.exp (betaChi * ∑ e ∈ incidentBonds V, coupling e σ) := by
    refine congrArg (fun t => Real.exp (betaChi * t)) (sum_congr rfl fun e _ => ?_)
    exact congrArg₂ (fun a b => ⟪a,b⟫_ℝ) (he e.1) (he _)
  rw [density,conditionalDensity,hw,Real.log_div (Real.exp_pos _).ne' (partition_pos _ _ _).ne',Real.log_exp]
  rfl

theorem continuous_logZ (V : Finset Site) : Continuous (logZ V) := by
  have h : logZ V = fun σ => betaChi * (∑ e ∈ incidentBonds V, coupling e σ) - Real.log (density V σ) := by
    funext σ
    rw [log_density]
    ring
  rw [h]
  exact (continuous_const.mul (continuous_finsetSum _ fun e _ => (coupling e).continuous)).sub (continuous_log_density V)

/-- The open box with times between a and b. -/
@[expose] def room (t : Fin 3) (s : ℕ) (a b : ℤ) (u v : Bool) : Finset Site :=
  cuboid (site t a 0 0) (site t b (extent s u) (extent s v))

theorem mem_room : x ∈ room t s a b u v ↔
    (a < x t ∧ x t < b) ∧ (0 < x (t+1) ∧ x (t+1) < extent s u) ∧ (0 < x (t+2) ∧ x (t+2) < extent s v) := by
  rw [room,cuboid,Fintype.mem_piFinset,forall_axis t]
  simp only [mem_Ioo,site_time,site_first,site_second]

@[expose] noncomputable def volume (t : Fin 3) (s : ℕ) (a b : ℤ) (u v : Bool) : C(Ω,ℝ) :=
  ⟨logZ (room t s a b u v),continuous_logZ _⟩

/-- Reading of the sheet at time τ: its bonds and its own density. -/
@[expose] noncomputable def plate (ν : ProbabilityMeasure Ω) (t : Fin 3) (s : ℕ) (τ : ℤ) (u v : Bool) : C(Ω,ℝ) :=
  betaChi • (∑ e ∈ (incidentBonds (sheet t s τ u v)).filter (fun e => e.2 ≠ t), coupling e) - loglaw ν (sheet t s τ u v)

private theorem unit_cases (t k : Fin 3) : let v : Site := Pi.single k 1
    (k = t ∧ v t = 1 ∧ v (t+1) = 0 ∧ v (t+2) = 0) ∨
      (k ≠ t ∧ v t = 0 ∧ ((v (t+1) = 1 ∧ v (t+2) = 0) ∨ (v (t+1) = 0 ∧ v (t+2) = 1))) := by
  fin_cases t <;> fin_cases k <;> simp

/-- Only the faces are read besides the inside. -/
theorem room_closed : neighborhood (room t s a b u v) ⊆ wall t s a b u v ∪ room t s a b u v := by
  intro x hx
  have h : ∃ e : Site × Fin 3, (e.1 ∈ room t s a b u v ∨ target e ∈ room t s a b u v) ∧ (x = e.1 ∨ x = target e) := by
    rw [neighborhood,mem_union,mem_union,mem_image,mem_image] at hx
    rcases hx with hx | ⟨e,he,rfl⟩ | ⟨e,he,rfl⟩
    · exact ⟨(x,0),.inl hx,.inl rfl⟩
    · exact ⟨e,mem_incident.mp he,.inl rfl⟩
    · exact ⟨e,mem_incident.mp he,.inr rfl⟩
  obtain ⟨⟨y,k⟩,h₁,h₂⟩ := h
  have hab : a ≤ b := by
    simp only [mem_room] at h₁
    omega
  have hu := unit_cases t k
  dsimp only at hu
  have e₀ (i : Fin 3) : target (y,k) i = y i + (Pi.single k 1 : Site) i := rfl
  simp only [mem_room,e₀] at h₁
  rw [mem_union,mem_wall hab,mem_room]
  rcases h₂ with rfl | rfl
  · omega
  · simp only [e₀]
    omega

private theorem parts (ha : a < τ) (hb : τ < b) :
    room t s a b u v \ sheet t s τ u v = room t s a τ u v ∪ room t s τ b u v := by
  ext x
  simp only [mem_sdiff,mem_union,mem_room,mem_sheet]
  omega

private theorem apart : Apart (room t s a τ u v) (room t s τ b u v) := by
  refine disjoint_left.mpr fun ⟨y,k⟩ h₁ h₂ => ?_
  have hu := unit_cases t k
  dsimp only at hu
  have e₀ (i : Fin 3) : target (y,k) i = y i + (Pi.single k 1 : Site) i := rfl
  simp only [mem_incident,mem_room,e₀] at h₁ h₂
  omega

private theorem sheet_logic {p q : Prop} {z : ℤ} (ha : a < τ) (hb : τ < b) :
    (((a < z ∧ z < b) ∧ p ∨ (a < z ∧ z < b) ∧ q) ∧ ¬((((a < z ∧ z < τ) ∧ p) ∨ ((τ < z ∧ z < b) ∧ p)) ∨
      (((a < z ∧ z < τ) ∧ q) ∨ ((τ < z ∧ z < b) ∧ q)))) ↔ (z = τ ∧ p ∨ z = τ ∧ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp only [hp,hq,and_true,and_false,or_false,false_or,or_self,not_false_eq_true] <;>
    omega

private theorem bonds (ha : a+2 ≤ τ) (hb : τ+2 ≤ b) :
    incidentBonds (room t s a b u v) \ incidentBonds (room t s a b u v \ sheet t s τ u v) =
      (incidentBonds (sheet t s τ u v)).filter fun e => e.2 ≠ t := by
  ext ⟨y,k⟩
  have hu := unit_cases t k
  dsimp only at hu
  have e₀ (i : Fin 3) : target (y,k) i = y i + (Pi.single k 1 : Site) i := rfl
  rw [parts (by omega) (by omega)]
  simp only [mem_sdiff,mem_filter,mem_incident,mem_union,mem_room,mem_sheet,e₀]
  rcases hu with ⟨rfl,hu⟩ | ⟨hk,h₀,_⟩
  · simp only [ne_eq,not_true_eq_false,and_false,iff_false]
    omega
  · simp only [ne_eq,hk,not_false_eq_true,and_true,h₀,add_zero]
    exact sheet_logic (by omega) (by omega)

theorem room_cut (hν : IsFreeBoundaryState betaChi ν) (ha : a+2 ≤ τ) (hb : τ+2 ≤ b) (u v : Bool) :
    volume t s a b u v - volume t s a τ u v - volume t s τ b u v = plate ν t s τ u v - link ν t s a τ b u v := by
  let N := room t s a b u v
  let P := sheet t s τ u v
  let J := wall t s a b u v
  have hP : P ⊆ N := fun x hx => by
    have := (mem_sheet u v).mp hx
    exact mem_room.mpr (by omega)
  have hJ : Disjoint J N := disjoint_left.mpr fun x h₁ h₂ => by
    have h₃ := (mem_wall (by omega) u v).mp h₁
    have h₄ := mem_room.mp h₂
    omega
  have hd : Disjoint (room t s a τ u v) (room t s τ b u v) := disjoint_left.mpr fun x h₁ h₂ => by
    have h₃ := mem_room.mp h₁
    have h₄ := mem_room.mp h₂
    omega
  ext σ
  have k₁ := congrArg Real.log (known_local (inRegion_of_gibbs (free_isGibbs hν) (J ∪ N)) hP hJ room_closed σ)
  rw [log_known,log_cond,log_density,log_density] at k₁
  have k₂ : logZ (N \ P) σ = logZ (room t s a τ u v) σ + logZ (room t s τ b u v) σ := by
    rw [parts (by omega) (by omega)]
    exact logZ_union hd apart σ
  have k₃ : (∑ e ∈ incidentBonds N, coupling e σ) - (∑ e ∈ incidentBonds (N \ P), coupling e σ) =
      ∑ e ∈ (incidentBonds P).filter (fun e => e.2 ≠ t), coupling e σ := by
    rw [← bonds ha hb,sum_sdiff_eq_sub]
    exact fun e he => mem_incident.mpr ((mem_incident.mp he).imp (fun h => (mem_sdiff.mp h).1) fun h => (mem_sdiff.mp h).1)
  change logZ N σ - logZ (room t s a τ u v) σ - logZ (room t s τ b u v) σ =
    (betaChi • (∑ e ∈ (incidentBonds P).filter (fun e => e.2 ≠ t), coupling e)) σ - Real.log _ -
      (Real.log _ - Real.log _ - Real.log _)
  rw [ContinuousMap.smul_apply,ContinuousMap.sum_apply,← k₃,smul_eq_mul]
  linear_combination k₁ + k₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned
