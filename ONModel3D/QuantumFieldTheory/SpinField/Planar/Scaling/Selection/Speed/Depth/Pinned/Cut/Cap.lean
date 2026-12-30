module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Cut.Mirror
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The slab reading. It is the second lateral difference of the partition
function of a box, with half of the reading of each of the two time faces
added. It reads only times inside the slab, is even under the reflection
of the slab, and two adjacent slabs add up to a small error. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

open MeasureTheory Filter Finset StatisticalMechanics NonGaussian
open Chain.Scale.Report.Gain.Carrier (logZ logZ_shift)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open Slab (turn Half)
open Stress.Fixed.Construction.Mesh.Rotation.Spectrum (along)
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {s : ℕ} {t : Fin 3} {a b l n τ : ℤ} {u v : Bool} {X : C(Ω,ℝ)}

private theorem along_coords (t : Fin 3) (n : ℤ) : along t n t = n ∧ along t n (t+1) = 0 ∧ along t n (t+2) = 0 := by
  unfold along
  fin_cases t <;> simp

private theorem mirror_coords (t : Fin 3) (k : ℤ) (x : Site) :
    axisReflection t k x t = k - x t ∧ axisReflection t k x (t+1) = x (t+1) ∧ axisReflection t k x (t+2) = x (t+2) := by
  unfold axisReflection
  fin_cases t <;> simp

private theorem site_ext (t : Fin 3) {x y : Site} (h₀ : x t = y t) (h₁ : x (t+1) = y (t+1)) (h₂ : x (t+2) = y (t+2)) : x = y :=
  funext ((forall_axis t).mpr ⟨h₀,h₁,h₂⟩)

private theorem mem_shift {w x : Site} {K : Finset Site} : x ∈ move w K ↔ x-w ∈ K := by
  rw [← mem_move w (x-w),add_sub_cancel]

theorem volume_move (t : Fin 3) (s : ℕ) (a b n : ℤ) (u v : Bool) :
    (volume t s a b u v).comp (Slab.move (along t n)) = volume t s (a+n) (b+n) u v := by
  ext σ
  refine (logZ_shift _ _ σ).trans (congrArg (logZ · σ) ?_)
  ext x
  obtain ⟨h₀,h₁,h₂⟩ := along_coords t n
  rw [mem_shift,mem_room,mem_room]
  simp only [Pi.sub_apply,h₀,h₁,h₂]
  omega

private theorem sheet_move (t : Fin 3) (s : ℕ) (τ n : ℤ) (u v : Bool) : move (along t n) (sheet t s τ u v) = sheet t s (τ+n) u v := by
  ext x
  obtain ⟨h₀,h₁,h₂⟩ := along_coords t n
  rw [mem_shift,mem_sheet,mem_sheet]
  simp only [Pi.sub_apply,h₀,h₁,h₂]
  omega

theorem plate_move (hν : IsFreeBoundaryState betaChi ν) (t : Fin 3) (s : ℕ) (τ n : ℤ) (u v : Bool) :
    (plate ν t s τ u v).comp (Slab.move (along t n)) = plate ν t s (τ+n) u v := by
  have h₁ := loglaw_move hν (along t n) (sheet t s τ u v)
  rw [sheet_move] at h₁
  have h₂ : (∑ e ∈ (incidentBonds (sheet t s τ u v)).filter (fun e => e.2 ≠ t), coupling e).comp (Slab.move (along t n)) =
      ∑ e ∈ (incidentBonds (sheet t s (τ+n) u v)).filter (fun e => e.2 ≠ t), coupling e := by
    ext σ
    rw [ContinuousMap.comp_apply,ContinuousMap.sum_apply,ContinuousMap.sum_apply,sum_filter,sum_filter,← sheet_move,
      ← sum_move_incident]
    refine sum_congr rfl fun e _ => ?_
    split
    · change inner ℝ (σ (along t n + e.1)).val (σ (along t n + (e.1 + Pi.single e.2 1))).val =
        inner ℝ (σ (along t n + e.1)).val (σ (along t n + e.1 + Pi.single e.2 1)).val
      rw [add_assoc]
    · rfl
  rw [plate,ContinuousMap.sub_comp,ContinuousMap.smul_comp,h₁,h₂,plate]

theorem plate_reads (ν : ProbabilityMeasure Ω) (t : Fin 3) (s : ℕ) (τ : ℤ) (u v : Bool) :
    DependsOn (plate ν t s τ u v) {x : Site | x t = τ} := by
  intro σ σ' h
  have h₁ : loglaw ν (sheet t s τ u v) σ = loglaw ν (sheet t s τ u v) σ' :=
    loglaw_reads ν _ fun x hx => h x ((mem_sheet u v).mp hx).1
  have h₂ (e : Site × Fin 3) (he : e ∈ (incidentBonds (sheet t s τ u v)).filter fun e => e.2 ≠ t) : coupling e σ = coupling e σ' := by
    obtain ⟨he,hn⟩ := mem_filter.mp he
    have hk : target e t = e.1 t := by
      change e.1 t + (Pi.single e.2 1 : Site) t = _
      rw [Pi.single_eq_of_ne hn.symm,add_zero]
    have h₃ : e.1 t = τ := by
      rcases mem_incident.mp he with h | h
      · exact ((mem_sheet u v).mp h).1
      · exact hk.symm.trans ((mem_sheet u v).mp h).1
    change inner ℝ (σ e.1).val (σ (target e)).val = inner ℝ (σ' e.1).val (σ' (target e)).val
    rw [h e.1 h₃,h (target e) (hk.trans h₃)]
  simp only [plate,ContinuousMap.sub_apply,ContinuousMap.smul_apply,ContinuousMap.sum_apply,h₁,sum_congr rfl h₂]

theorem volume_reads (t : Fin 3) (s : ℕ) (a b : ℤ) (u v : Bool) : DependsOn (volume t s a b u v) {x : Site | a ≤ x t ∧ x t ≤ b} := by
  by_cases hab : a ≤ b
  · refine (logZ_reads _).mono fun x hx => ?_
    rcases mem_union.mp (room_closed (mem_coe.mp hx)) with h | h
    · exact ((mem_wall hab u v).mp h).1
    · have := (mem_room.mp h).1
      exact ⟨this.1.le,this.2.le⟩
  · have he : room t s a b u v = ∅ := by
      ext x
      simp only [mem_room,notMem_empty,iff_false]
      omega
    intro σ σ' h
    refine logZ_reads _ fun x hx => absurd (mem_coe.mp hx) ?_
    rw [he]
    simp [neighborhood,incidentBonds]

/-- Slab reading with times from 0 to l. -/
@[expose] noncomputable def cap (ν : ProbabilityMeasure Ω) (t : Fin 3) (s : ℕ) (l : ℤ) : C(Ω,ℝ) :=
  second (volume t s 0 l) + (2:ℝ)⁻¹ • (second (plate ν t s 0) + second (plate ν t s l))

theorem second_comp (e : Bool → Bool → C(Ω,ℝ)) (m : C(Ω,Ω)) : (second e).comp m = second fun u v => (e u v).comp m := rfl

theorem cap_reads (ν : ProbabilityMeasure Ω) (t : Fin 3) (s : ℕ) (hl : 0 ≤ l) : DependsOn (cap ν t s l) {x : Site | 0 ≤ x t} := by
  intro σ σ' h
  have h₁ (u v : Bool) : volume t s 0 l u v σ = volume t s 0 l u v σ' := volume_reads t s 0 l u v fun x hx => h x hx.1
  have h₂ (u v : Bool) : plate ν t s 0 u v σ = plate ν t s 0 u v σ' := plate_reads ν t s 0 u v fun x hx => h x (Eq.ge hx)
  have h₃ (u v : Bool) : plate ν t s l u v σ = plate ν t s l u v σ' := plate_reads ν t s l u v fun x hx => h x (hl.trans (Eq.ge hx))
  simp only [cap,second,ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.sub_apply,h₁,h₂,h₃]

theorem cap_turn (hν : IsFreeBoundaryState betaChi ν) (t : Fin 3) (s : ℕ) (l : ℤ) (σ : Ω) :
    cap ν t s l (turn t (Slab.move (along t l) σ)) = cap ν t s l σ := by
  obtain ⟨a₀,a₁,a₂⟩ := along_coords t l
  have he : turn t (Slab.move (along t l) σ) = σ ∘ axisReflection t l := by
    funext x
    change σ (along t l + axisReflection t 0 x) = σ (axisReflection t l x)
    refine congrArg σ (site_ext t ?_ ?_ ?_) <;>
      simp only [Pi.add_apply,a₀,a₁,a₂,(mirror_coords t _ x).1,(mirror_coords t _ x).2.1,(mirror_coords t _ x).2.2] <;> ring
  have h₁ (u v : Bool) : volume t s 0 l u v (σ ∘ axisReflection t l) = volume t s 0 l u v σ := by
    refine logZ_mirror (fun x => ?_) σ
    obtain ⟨m₀,m₁,m₂⟩ := mirror_coords t l x
    rw [mem_room,mem_room,m₀,m₁,m₂]
    omega
  have h₂ (u v : Bool) : plate ν t s 0 u v (σ ∘ axisReflection t l) = plate ν t s l u v σ := by
    refine Eq.trans (plate_reads ν t s 0 u v fun x hx => ?_) (congrArg (· σ) ((plate_move hν t s 0 l u v).trans (by rw [zero_add])))
    change σ (axisReflection t l x) = σ (along t l + x)
    have hx : x t = 0 := hx
    refine congrArg σ (site_ext t ?_ ?_ ?_) <;>
      simp only [Pi.add_apply,a₀,a₁,a₂,(mirror_coords t _ x).1,(mirror_coords t _ x).2.1,(mirror_coords t _ x).2.2,hx] <;> ring
  have h₃ (u v : Bool) : plate ν t s l u v (σ ∘ axisReflection t l) = plate ν t s 0 u v σ := by
    refine Eq.trans (congrArg (· (σ ∘ axisReflection t l)) ((plate_move hν t s 0 l u v).trans (by rw [zero_add])).symm)
      (plate_reads ν t s 0 u v fun x hx => ?_)
    change σ (axisReflection t l (along t l + x)) = σ x
    have hx : x t = 0 := hx
    refine congrArg σ (site_ext t ?_ ?_ ?_) <;>
      simp only [Pi.add_apply,a₀,a₁,a₂,(mirror_coords t _ _).1,(mirror_coords t _ _).2.1,(mirror_coords t _ _).2.2,hx] <;> ring
  rw [he]
  simp only [cap,second,ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.sub_apply,h₁,h₂,h₃,smul_eq_mul]
  ring

theorem cap_glue (hν : IsFreeBoundaryState betaChi ν) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    cap ν t s (a+b) - cap ν t s a - (cap ν t s b).comp (Slab.move (along t a)) = -second (link ν t s 0 a (a+b)) := by
  have h (u v : Bool) := room_cut (t := t) (s := s) (a := 0) (τ := a) (b := a+b) hν (by omega) (by omega) u v
  have h₁ (u v : Bool) : (volume t s 0 b u v).comp (Slab.move (along t a)) = volume t s a (a+b) u v := by
    rw [volume_move,zero_add,add_comm b a]
  have h₂ (u v : Bool) : (plate ν t s 0 u v).comp (Slab.move (along t a)) = plate ν t s a u v := by rw [plate_move hν,zero_add]
  have h₃ (u v : Bool) : (plate ν t s b u v).comp (Slab.move (along t a)) = plate ν t s (a+b) u v := by
    rw [plate_move hν,add_comm b a]
  have h₄ (u v : Bool) : volume t s 0 (a+b) u v = volume t s 0 a u v + volume t s a (a+b) u v + plate ν t s a u v - link ν t s 0 a (a+b) u v := by
    rw [add_sub_assoc,← h u v]
    abel
  simp only [cap,ContinuousMap.add_comp,ContinuousMap.smul_comp,second_comp,h₁,h₂,h₃]
  simp only [second,h₄]
  module

theorem cap_small (hν : IsFreeBoundaryState betaChi ν) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s : ℕ in atTop, ∀ (t : Fin 3) (a b : ℕ), s ≤ a → s ≤ b → a+b ≤ 8*s →
    Small ν t s C (cap ν t s (a+b) - cap ν t s a - (cap ν t s b).comp (Slab.move (along t a))) := by
  obtain ⟨C,hC,h⟩ := link_small hν 8
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop 2] with s hs hs₁ t a b ha hb hab
  rw [cap_glue hν (by omega) (by omega)]
  exact (hs t 0 (a+b) a (by omega) (by omega) (by omega) (by omega)).neg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned
