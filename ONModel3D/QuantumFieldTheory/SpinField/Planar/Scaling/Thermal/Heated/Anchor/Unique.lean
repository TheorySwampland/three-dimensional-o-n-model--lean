module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Anchor.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Anchor.Reconstruction

/-! Two fixed-dose sequences agree as soon as a single calibrated
axis pair agrees and their unscaled high charges have the same local
ratios. The second sequence need not satisfy any mass or positivity
hypothesis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Anchor

open Critical Critical.Interaction Collision Filter NonGaussian QFTInfra.Foundation
open Equator.Rigid (line)
open NonGaussian.Harmonic.Pair (axisPoint axis_ne)
open Reheat (profile)
open Reheat.Sparse (Compare Multiple observes)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {T : ℕ → ℝ} {q η δ : ℝ}
    {u v : ℕ → ℕ} {P Q R : FieldLaw 2}

def Touch (f g : ℕ → ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ᶠ k : ℕ × ℕ in atTop ×ˢ atTop, |f k.1 - g k.2| ≤ ε

theorem Touch.eq {f g : ℕ → ℝ} {x y : ℝ} (h : Touch f g)
    (hf : Tendsto f atTop (𝓝 x)) (hg : Tendsto g atTop (𝓝 y)) : x = y := by
  have ha := hf.comp (tendsto_fst : Tendsto Prod.fst (atTop ×ˢ (atTop : Filter ℕ)) atTop)
  have hb := hg.comp (tendsto_snd : Tendsto Prod.snd ((atTop : Filter ℕ) ×ˢ atTop) atTop)
  have hl : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  refine ge_of_tendsto hl ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact le_of_tendsto_of_tendsto_of_frequently (ha.sub hb).abs tendsto_const_nhds (h ε hε)

def Match (ν : State) (S : LatticeFamily) (p : RealTest) (T : ℕ → ℝ) (q : ℝ)
    (u v : ℕ → ℕ) (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) : Prop :=
  (∃ r > (0:ℝ), Touch (fun i => Reheat.value ν S p T q (u i) (hu i) r)
    (fun j => Reheat.value ν S p T q (v j) (hv j) r)) ∧
  ∃ᶠ m in atTop, Compare (band T q u) (mesh u hu) (band T q v) (mesh v hv) m

theorem Match.unique (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hg : Equator.Rigid.Growth ν η) (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (h : HeatedLimit ν S p T q u Q P) (h' : HeatedLimit ν S p T q v Q R)
    (hs : Reheat.Strict (profile P) δ) (hm : Match ν S p T q u v h.pos h'.pos) : P = R := by
  obtain ⟨⟨r,hr,ht⟩,ha⟩ := hm
  have he := ht.eq (Reheat.axis_limit hν hS hp h hT hq r hr)
    (Reheat.axis_limit hν hS hp h' hT hq r hr)
  have hu := hs.positive r hr
  rw [Reheat.Axis.component P hr,Reheat.Axis.component R hr] at he
  rw [Reheat.Axis.component P hr] at hu
  have h₀ : line P r = line R r := mul_left_cancel₀ two_ne_zero he
  have h₁ : line P r ≠ 0 := (pos_of_mul_pos_right hu zero_le_two).ne'
  have h₂ := h₀.symm.trans_ne h₁
  have hi : Function.Injective (![axisPoint r,0] : Config 2 2) :=
    Matrix.injective_pair_iff_ne.mpr (axis_ne hr)
  obtain ⟨_,_,hP,hk,hk'⟩ := reconstructs hS hT hq h hi h₁
  obtain ⟨_,_,hR,hl,hl'⟩ := reconstructs hS hT hq h' hi h₂
  have ta := tracks hS hT hq h hν hp
  have tb := tracks hS hT hq h' hν hp
  apply eq hν hS hp hg hT hq h h'
  rintro _ hn ⟨n,rfl⟩ l x hx
  obtain ⟨m,⟨W,hw,hd⟩,hm⟩ := (ha.and_eventually (eventually_ge_atTop n)).exists
  have hh := hd.agree ta tb hP hk hk' hR hl hl' hi
    (a := ![0,0]) h₀ h₂ (observes _ _ _ m) (observes _ _ _ m) hw (by omega)
  have hc : Multiple (Equator.Magnetic.kernel P) (Equator.Magnetic.kernel R) (m+m) 1 :=
    fun b y hy => (hh b y hy).trans (one_mul _).symm
  exact (hc.descend hP hk hR hl hi (a := ![0,0]) h₀ h₂ hm l x hx).trans (one_mul _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Anchor
end
