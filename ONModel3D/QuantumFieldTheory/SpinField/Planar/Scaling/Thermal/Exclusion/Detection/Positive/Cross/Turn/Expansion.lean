module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Turn.Image
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Turn.Twirl
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Detect

/-! Rotate the same positive preparation at every scale. The free
prediction cost does not change. Radial transport consequently
gives an expansion with a uniform norm bound at every initial radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Turn

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open scoped Topology
open Selection.Threshold (Fiber)
open Mixing (Resolution RegularHeat Observed pull)
open Delete.Exterior (SourceField System Motion Near limits leaf radius_limit plate_limit)
open Wall (Observable)

variable {ι : Type*} {l : Filter ι} {P : Fiber} {A : Frame P l}
  {x y : P.E} {a : Circle} {p : ι → ℕ} {X : ι → Observable}

theorem observed (h : Observed A X p x)
    (h' : Observed A (fun i => twirl a (X i)) p y) : Image A a x y := by
  have ht := h.strong.add h'.strong
  rw [zero_add] at ht
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) ht
  rw [wave_twirl]
  exact (dist_triangle _ (act a (wave (p i) (X i))) _).trans
    (add_le_add (((act a).isometry.dist_eq _ _).trans (dist_comm ..)).le le_rfl)

variable [CompleteSpace P.E] {G : Motion P} {χ ψ : P.Charge}
  {N : ι → ℕ} {J : ℕ} {B d : ℝ} {ξ : ℝ → P.E}
  {Q : ℝ × ℕ × ι → Wall.Pair} {V : Ultrafilter (ℝ × ℕ × ι)}

def Expansion (A : Frame P l) (G : Motion P) (a : Circle) (ξ : ℝ → P.E) (d C : ℝ) : Prop :=
  ∀ t > (0:ℝ), ∃ v : Resolution P, ‖v.state 0‖ ≤ C/t^d ∧
    ∀ k, Image A a (ξ (2^k*t)) (G.terminal (2^k*t) (v.state k))

theorem expand [l.NeBot] (h : System A G N J B) (ht : Current.BoundedTwist)
    (hn : Tendsto N l atTop) (hh : RegularHeat P) (hc : G.Charge χ ψ)
    (hw : (V : Filter _) ≤ limits l atTop)
    (hs : SourceField A ξ N Q) (ho : Near (limits l atTop) (fun z => N z.2.2) Q d) :
    ∃ C, ∀ a, Expansion (pull A (leaf.mono_left hw)) G a ξ d C := by
  obtain ⟨D,hD,hq⟩ := ho
  have hf := Mixing.factor_pos J
  refine ⟨B*D*(Mixing.factor J)^d,fun a t ht' => ?_⟩
  let s := t / Mixing.factor J
  let r (i : ι) := ⌊s*N i⌋₊
  have h₀ : 0 < s := div_pos ht' hf
  have he : Mixing.factor J*s = t := mul_div_cancel₀ _ hf.ne'
  have hr : Tendsto (fun i => (r i:ℝ)/N i) l (𝓝 s) := radius_limit hn h₀
  have hr' : ∀ᶠ i in l, 2 ≤ r i :=
    ((tendsto_nat_floor_mul_atTop _ h₀).comp hn).eventually_ge_atTop 2
  have hi := h.first ht hn hh hc h₀ hr hr' (leaf.mono_left hw)
  let hu := (h.transport hn hc h₀ hr (leaf.mono_left hw)).chart hh h.price.le hi
  have hz := hu.expand (fun z => twirl a (Q z).X) (D/s^d) (by positivity)
  have hb := (hq s h₀).filter_mono hw
  obtain ⟨v,hv,hk⟩ := hz (by
    filter_upwards [hb,(leaf.mono_left hw).eventually hr'] with z hz h₁
    have ha : 0 < ⌊s*N z.2.2⌋₊ := lt_of_lt_of_le (by decide : 0 < 2) h₁
    exact ⟨locality a hz.1,fun _ => (Q z).near_nonneg _,(cost a hz.1 ha).trans_le hz.2⟩)
  refine ⟨v,hv.trans_eq ?_,fun k => ?_⟩
  · rw [show s = t/Mixing.factor J from rfl,Real.div_rpow ht'.le hf.le]
    field_simp
  have htime := Mixing.grid_time (plate_limit hr J) k
  simp only [← Mixing.distance_add,he] at htime
  refine observed (hs.observed hw (by positivity) htime) ?_
  rw [← he]
  exact hk k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Turn
end
