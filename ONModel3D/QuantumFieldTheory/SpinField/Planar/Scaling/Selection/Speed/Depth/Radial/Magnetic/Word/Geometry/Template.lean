module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Label
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Select one separation constant for all original and inverted point
rows. The inner rows and their own units fit inside the middle sphere,
and the outer rows stay clear of it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry

open Network Diagram Cut
open QFTInfra.Foundation (Point radius)
open Finset
open scoped Classical
open Filter
open Stress.Insertion.Radial (Word)
open scoped Topology

variable {s : Shape} {A B ε : ℝ} {x : Data s}
    {u v : Atom s} {w z : Multiset (Atom s)} {t : Point 2} {r : ℝ}
    {κ : Type} [Fintype κ] {a b : ℝ}
    {c : κ → Eliminate.Label a b →₀ ℝ} {d : κ → Mobius.Table.Outside →₀ ℝ}

def Spaced {n : ℕ} (ε : ℝ) (y : Fin n → Point 2) :=
  ∀ i j, i ≠ j → ε + ε < radius (y i - y j)

theorem spaced {n : ℕ} {y : Fin n → Point 2} (h : Function.Injective y) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Spaced ε y := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases hij : i = j
  · exact .of_forall fun _ h' => (h' hij).elim
  have h₀ : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun e : ℝ => e + e) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_add] using h₀.add h₀
  exact (ht.eventually_lt_const
    (Stress.Geometry.radius_pos (sub_ne_zero.mpr (h.ne hij)))).mono fun _ he _ => he

structure Margin (ε : ℝ) (c : κ → Eliminate.Label a b →₀ ℝ)
    (d : κ → Mobius.Table.Outside →₀ ℝ) : Prop where
  positive : 0 < ε
  small : ε ≤ 1/4
  inner : ∀ k, ∀ w : (c k).support, Spaced ε w.val.val.point
  outer : ∀ k, ∀ w : (d k).support, Spaced ε w.val.val.outer

theorem margin (c : κ → Eliminate.Label a b →₀ ℝ) (d : κ → Mobius.Table.Outside →₀ ℝ) :
    ∃ ε, Margin ε c d := by
  have h₁ : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ k, ∀ w : (c k).support, Spaced ε w.val.val.point :=
    eventually_all.mpr fun _ => eventually_all.mpr fun w => spaced w.val.val.distinct
  have h₂ : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ k, ∀ w : (d k).support, Spaced ε w.val.val.outer :=
    eventually_all.mpr fun _ => eventually_all.mpr fun w => spaced w.val.val.outer_distinct
  have ht : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ≤ 1/4 :=
    (eventually_le_nhds (by norm_num : (0:ℝ) < 1/4)).filter_mono nhdsWithin_le_nhds
  have hp : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,hp,he,hi,ho⟩ := (hp.and (ht.and (h₁.and h₂))).exists
  exact ⟨ε,hp,he,hi,ho⟩

theorem apart_points (hB : 0 < B) (x : Data s) (i : Chain s) (j : ℕ)
    {p q : Point 2} (h : ε + ε < radius (p-q)) (k l : Fin 2) :
    Apart B ε x (.inr (i,j,p,k)) (.inr (i,j,q,l)) := by
  have hs := scale_pos hB x i j
  rw [Apart,unit,unit,loc,loc,add_sub_add_left_eq_sub,← smul_sub,
    Stress.Geometry.radius_smul hs.le]
  exact lt_of_eq_of_lt (by ring) (mul_lt_mul_of_pos_left h hs)

theorem safe_points (hB : 0 < B) (he : 0 ≤ ε) (x : Data s) (i : Chain s) (j : ℕ)
    (hj : j < s.2.2 i + 1) (w : Word) (p : Fin w.length → Point 2)
    (hs : Spaced ε p) (hp : ∀ k, radius (p k) ≤ 4) :
    Safe B ε x (points i j w p) := by
  let f (k : Fin w.length) : Atom s := .inr (i,j,p k,w.label k)
  have h (k l) (hkl : k ≠ l) : Apart B ε x (f k) (f l) :=
    apart_points hB x i j (hs k l hkl) _ _
  have hf : Function.Injective f := fun k l heq => by
    by_contra hn
    exact (h k l hn).ne hB he heq
  refine ⟨?_,Multiset.Nodup.map hf univ.nodup,?_⟩
  · intro u hu
    obtain ⟨k,_,rfl⟩ := Multiset.mem_map.mp hu
    exact ⟨hj,hp k⟩
  intro u hu v hv huv
  obtain ⟨k,_,rfl⟩ := Multiset.mem_map.mp hu
  obtain ⟨l,_,rfl⟩ := Multiset.mem_map.mp hv
  exact h k l fun hkl => huv (congrArg f hkl)

theorem left (hB : 0 < B) (he : ε ≤ 1/4) (hb : b ≤ 1/4)
    (x : Data s) (i : Chain s) (j : ℕ) (w : Eliminate.Label a b)
    (hu : u ∈ points i j w.val w.val.point) :
    Inside B ε x (x.2 i).1 (scale B x i j / 2) u := by
  obtain ⟨k,_,rfl⟩ := Multiset.mem_map.mp hu
  have hs := scale_pos hB x i j
  rw [Inside,loc,unit,add_sub_cancel_left,Stress.Geometry.radius_smul hs.le]
  linarith only [mul_le_mul_of_nonneg_right ((w.property k).2.le.trans hb) hs.le,
    mul_le_mul_of_nonneg_right he hs.le]

theorem right (hB : 0 < B) (he : ε ≤ 1/4)
    (x : Data s) (i : Chain s) (j : ℕ) (w : Mobius.Table.Outside)
    (hu : u ∈ points i j w.val w.val.outer) :
    Outside B ε x (x.2 i).1 (scale B x i j / 2) u := by
  obtain ⟨k,_,rfl⟩ := Multiset.mem_map.mp hu
  have hs := scale_pos hB x i j
  rw [Outside,loc,unit,add_sub_cancel_left,Stress.Geometry.radius_smul hs.le]
  linarith only [hs,mul_lt_mul_of_pos_left (w.val.outside k) hs,mul_le_mul_of_nonneg_right he hs.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry
end
