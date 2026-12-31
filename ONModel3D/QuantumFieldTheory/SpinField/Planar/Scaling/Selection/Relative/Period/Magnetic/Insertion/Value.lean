module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Axis.Mixed.Result
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Finite parts at a fixed configuration commute with linear readings, sums and products by constant jets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion

open Selection.Return.Local Selection.Return.Local.Response
open Letter.Period.Magnetic.Axis Letter.Period.Magnetic.Axis.Mixed

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
open scoped Classical Topology


open UniqueCFT.Rigidity
open UniqueCFT.Rigidity.Ward (average average_limit)
attribute [local instance] jetGroup jetSpace jetComplete

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {x y : ℕ → E} {a b : E}

def Value (x : ℕ → E) (a : E) : Prop := ∃ l : List ℝ, 1 ∉ l ∧ Tendsto (average l x) atTop (𝓝 a)

theorem Value.unique (h : Value x a) (hy : Tendsto x atTop (𝓝 b)) : a = b := by
  obtain ⟨l,hl,h⟩ := h
  exact tendsto_nhds_unique h (average_limit hl hy)

theorem Value.const (a : E) : Value (fun _ => a) a := ⟨[],by simp,tendsto_const_nhds⟩

theorem Value.map (hx : Value x a) (L : E →L[ℝ] F) : Value (fun n => L (x n)) (L a) := by
  obtain ⟨l,hl,h⟩ := hx
  refine ⟨l,hl,?_⟩
  change Tendsto (average l (L ∘ x)) atTop _
  have hm (l : List ℝ) (g : ℕ → E) : average l (L ∘ g) = L ∘ average l g := by
    induction l generalizing g with
    | nil => rfl
    | cons q l ih =>
      have he : (1-q)⁻¹ • Ward.difference q (L ∘ g) =
          L ∘ ((1-q)⁻¹ • Ward.difference q g) := by
        funext j
        simp only [Pi.smul_apply,Function.comp_apply,Ward.difference_apply,map_sub,map_smul]
      rw [Ward.average_cons,Ward.average_cons,he,ih]
  rw [hm]
  exact (L.continuous.tendsto _).comp h

theorem Value.add (hx : Value x a) (hy : Value y b) :
    Value (fun n => x n + y n) (a+b) := by
  obtain ⟨l,hl,hx⟩ := hx
  obtain ⟨k,hk,hy⟩ := hy
  refine ⟨l++k,by simp [hl,hk],?_⟩
  have ht := (average_limit hk hx).add (average_limit hl hy)
  rw [Ward.average_commute l k y] at ht
  exact (show Tendsto (average (l++k) (x+y)) atTop (𝓝 (a+b)) by rw [map_add,Ward.average_append,Ward.average_append]; exact ht)

theorem Value.sub (hx : Value x a) (hy : Value y b) :
    Value (fun n => x n - y n) (a-b) := by
  simpa only [_root_.neg_apply,ContinuousLinearMap.id_apply,sub_eq_add_neg] using
    hx.add (hy.map (-ContinuousLinearMap.id ℝ E))

theorem value_sum {κ : Type} (s : Finset κ) {v : κ → ℕ → E} {u : κ → E}
    (h : ∀ i ∈ s, Value (v i) (u i)) :
    Value (fun n => ∑ i ∈ s, v i n) (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Value.const 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h _ (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Value.scale (hx : Value x a) (c : ℝ) :
    Value (fun n => c • x n) (c • a) :=
  hx.map (c • ContinuousLinearMap.id ℝ E)

theorem Value.times {n : ℕ} {x : ℕ → Jet ℂ n} {a : Jet ℂ n}
    (hx : Value x a) (c : Jet ℂ n) :
    Value (fun j => c * x j) (c * a) :=
  hx.map (LinearMap.mulLeft ℝ c).toContinuousLinearMap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion
end
