module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Realization
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Dyadic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Sparse
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Lattice

/-! Recover dyadic rows at the price of a single fixed dilation.
The actual lattice multiplier changes only by the corresponding
magnetic power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian
open QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open Collision.Ring (spinUnit link factor reach)
open Harmonic.Spatial (index point unit unit_pos)
open Length.Return (Path Active Control)
open Reheat (Realization)
open Bond (price)
open scoped Topology

namespace Grid

variable {S : LatticeFamily} {Q : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Length.Band}
    {k v u : ℕ → ℕ}

theorem subsequence (h : Realization S b a z Q) (hk : Tendsto k atTop atTop) :
    Realization S (b ∘ k) (a ∘ k) (z ∘ k) Q := by
  refine ⟨h.fine.comp hk,h.mass.comp hk,h.unit.comp hk,h.field.1.comp hk,fun n f => ?_⟩
  obtain ⟨hf,hi,ht⟩ := h.field.2 n f
  exact ⟨hf,fun i => hi (k i),ht.comp hk⟩

theorem select (ha : Vanishing a) :
    ∃ (u k : ℕ → ℕ) (R : ℝ), StrictMono u ∧ StrictMono k ∧ 0 < R ∧
      Tendsto (fun i => (a (k i)).val / unit (u i)) atTop (𝓝 R) := by
  let v (i : ℕ) := Nat.log 2 (meshRadius (a i))
  have hv : Tendsto v atTop atTop := Reheat.tendsto_log_two.comp (meshRadius_tendsto ha)
  let d (i : ℕ) := (a i).val / unit (v i)
  have hd : ∀ᶠ i in atTop, d i ∈ Set.Icc (1/4 : ℝ) 1 := by
    filter_upwards [Tendsto.eventually_le_const zero_lt_one ha] with i hi
    have hm := Reheat.magnification_mem (meshRadius_pos (a i))
    have hh := Reheat.half_le_radius (a i)
    have he := meshRadius_mul_le_one hi
    unfold d unit v
    rw [div_inv_eq_mul]
    unfold Reheat.magnification at hm
    rw [Set.mem_Icc,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity),one_mul] at hm
    have hp := (a i).property
    have h₁ := mul_le_mul_of_nonneg_right hm.1 hp.le
    have h₂ := mul_le_mul_of_nonneg_right hm.2 hp.le
    constructor <;> linarith only [h₁,h₂,he,hh]
  obtain ⟨R,hR,f,hf,ht⟩ := isCompact_Icc.tendsto_subseq' hd.frequently
  obtain ⟨g,hg,hu⟩ := strictMono_subseq_of_tendsto_atTop (hv.comp hf.tendsto_atTop)
  exact ⟨_,_,R,hu,hf.comp hg,lt_of_lt_of_le (by norm_num) hR.1,ht.comp hg.tendsto_atTop⟩

def state (u : ℕ → ℕ) (b : ℕ → Length.Band) : Path :=
  fun n => XY.freeState (b (Function.invFun u n))

def physical (u : ℕ → ℕ) (z : ℕ → Spacing) (s : Spacing) : UnitFn :=
  fun a => let t := z (Function.invFun u (Nat.log 2 (meshRadius a)))
           ⟨s.val * t.val, mul_pos s.property t.property⟩

theorem multiplier (hu : StrictMono u) (z : ℕ → Spacing) (s : Spacing) (i : ℕ) :
    spinUnit (physical u z s) (u i) = s.val * (z i).val := by
  simp only [spinUnit, ← Length.Return.mesh_eq, physical, Decay.Flat.meshRadius_mesh,
    Nat.log_pow (by decide : 1 < 2), Function.leftInverse_invFun hu.injective i]

theorem row (hu : StrictMono u) (b : ℕ → Length.Band) (i : ℕ) :
    state u b (u i) = XY.freeState (b i) := by
  rw [state,Function.leftInverse_invFun hu.injective i]

theorem lift (hu : StrictMono u) (hv : Tendsto v atTop (map u atTop)) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧ ∀ᶠ i in atTop, u (j i) = v i := by
  refine ⟨Function.invFun u ∘ v,Tendsto.comp ?_ hv,?_⟩
  · rw [tendsto_map'_iff, Function.LeftInverse.id (Function.leftInverse_invFun hu.injective)]
    exact tendsto_id
  exact (hv.eventually (eventually_map.mpr (Eventually.of_forall
    fun i => congrArg u (Function.leftInverse_invFun hu.injective i)) :
    ∀ᶠ n in map u atTop, u (Function.invFun u n) = n))

end Grid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit
end
