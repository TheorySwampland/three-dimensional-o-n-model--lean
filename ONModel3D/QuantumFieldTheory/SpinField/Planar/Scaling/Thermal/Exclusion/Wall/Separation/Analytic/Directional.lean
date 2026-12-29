module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Table

/-! A single central Ward limit supplies the directional derivative.
Growth at each fixed radius gives both the first-difference bounds
and the mixed second differences on the intervening lattice paths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Walk

open Filter
open scoped Topology
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report renaming Test → TestBound

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {r t D : ℝ} {m n : ℕ}
    {U : Ultrafilter (ℝ × ι)} {W : ι → Stress.Fixed.Observable}
    {x : ι → Fin m → Site} {X : ι → Fin m → Stress.Fixed.Observable}
    {g : ℝ → ι → ℝ}

def differences (e : Fin n ≃ Fin m × Fin 3) (N : ι → ℕ)
    (x : ι → Fin m → Site) (W : ι → Stress.Fixed.Observable)
    (X : ι → Fin m → Stress.Fixed.Observable) (v : Fin n → ℝ) (z : ℝ × ι) :=
  ∑ j, v j * value (W z.2) (x z.2) (letters e ⌊z.1*N z.2⌋₊ z.1⁻¹ (X z.2) j)

theorem directional (ht : Current.BoundedTwist) (hn : Tendsto N l atTop)
    (hw : ∀ i, TestBound (W i) 1) (hr : 0 < r) (hu : r ≤ 1)
    (hX : ∀ k, Priced l N (fun i => X i k))
    (hx : ∀ᶠ i in l, Clear (N i) r (W i) (x i))
    (hU : (U : Filter (ℝ × ι)) ≤ (𝓝[>] (0:ℝ)).curry l)
    (e : Fin n ≃ Fin m × Fin 3) (v : Fin n → ℝ)
    (had : ∀ᶠ u in 𝓝 t, Tendsto (fun z =>
      trajectory N x W X id e z (ticks ι id v t u z) - g u z.2) (U : Filter (ℝ × ι)) (𝓝 0))
    (he : Tendsto (differences e N x W X v) (U : Filter (ℝ × ι)) (𝓝 D)) :
    Response (U : Filter (ℝ × ι)) (fun z => z.1⁻¹) (fun u z => g u z.2) t D := by
  have hs : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ha : ∀ᶠ j in 𝓝[>] (0:ℝ), 0 < id j := self_mem_nhdsWithin
  obtain ⟨B,_,hb⟩ := first ht hn hw hr hu hX hx hs ha e v t
  obtain ⟨M,hM,hm⟩ := mixed ht hn hw hr hu hX hx hs ha e v t
  have hsu : Tendsto (fun z : ℝ × ι => z.1⁻¹) (U : Filter (ℝ × ι)) atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_fst.mono_left (hU.trans curry_le_prod))
  refine center (a := fun _ => 0) (v := v) (X := trajectory N x W X id e)
    (p := ticks ι id v t) hsu hM.le ?_ had ?_ (hb.filter_mono hU) ?_
  · refine .of_forall fun u j => ?_
    rw [zero_add]
    exact rounded hsu _
  · exact hm.mono fun _ hi => hi.filter_mono hU
  obtain ⟨_,_,hf⟩ := costs hX hr hu
  have ho : Tendsto Prod.snd (U : Filter (ℝ × ι)) l := tendsto_snd.mono_left (hU.trans curry_le_prod)
  refine he.congr' ?_
  filter_upwards [ho.eventually hf] with z hz
  have hW : IsBoundedObservable (W z.2) := ⟨(hw _).1,1,(hw _).2⟩
  have hz' : move e ⌊z.1*N z.2⌋₊ (x z.2) (ticks ι id v t t z) = x z.2 := by
    funext k j
    simp [move,ticks]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [trajectory,increment hW (fun k => (hz k).1),lattice]
  simp only [id_eq,hz',letters]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Walk
end
