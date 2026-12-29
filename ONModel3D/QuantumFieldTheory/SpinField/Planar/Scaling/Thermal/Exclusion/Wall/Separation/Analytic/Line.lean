module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Column
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-! To differentiate the marked column, move just its first site.
The lattice difference is taken at the original site and the other
letters stay fixed. The step is allowed to tend to zero after the
lattice spacing has gone to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Experiment

open Filter QFTInfra.Foundation QFTInfra.CFT
open scoped Topology
open Stress.Fixed renaming Observable → Probe
open Stress.Fixed.Gap.Report renaming Test → TestBound

variable {ι : Type*} {l : Filter ι} {U : Ultrafilter ι} {V : Ultrafilter (ℝ × ι)}
    {Z : Experiment ι} {A B C : ℝ} {p d : ℕ} {s : Marks} {t : ℝ} {v : Point 2}

def shifted (Z : Experiment ι) (j : Fin 3) (z : ℝ × ι) :=
  step z.1 (Z.N z.2) j (Z.T j z.2)

theorem Fits.shift_price (h : Z.Fits l p d A B C)
    (hb : Current.BoundedTwist) (hC : 0 < C)
    (hV : (V : Filter (ℝ × ι)) ≤ (𝓝[>] (0:ℝ)).curry l) (j : Fin 3) :
    ∃ K > (0:ℝ), Widths (V : Filter (ℝ × ι)) (Z.N ∘ Prod.snd) 4 K (Z.shifted j) := by
  have hs : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hp : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < id u := self_mem_nhdsWithin
  have he (u : ℝ) (i : ι) :
      (Pi.single j (⌊u*Z.N i⌋₊:ℤ) : Site) ∈ box ⌊u*Z.N i⌋₊ := by
    rw [Critical.mem_box_norm,Pi.norm_single,Int.norm_natCast]
  obtain ⟨K,hK,hk⟩ := (h.stress j).quotient hb h.grows hC hs hp 1
    (fun u i => [Pi.single j (⌊u*Z.N i⌋₊:ℤ)])
    (.of_forall fun u => .of_forall fun i => ⟨rfl,by simp [he]⟩)
  refine ⟨K,hK,fun a ha hu => ?_⟩
  simpa only [shifted,step,Function.comp_apply,id_eq,pow_one,jumps]
    using (hk a ha hu).filter_mono hV

abbrev indices (s : Marks) :
    Fin ((s.length+2+1)*3) ≃ Fin (s.length+2+1) × Fin 3 := finProdFinEquiv.symm

def direction (s : Marks) (j : Fin 3) (k : Fin ((s.length+2+1)*3)) : ℝ :=
  if k = (indices s).symm (0,j) then 1 else 0

theorem difference_first (Z : Experiment ι) (s : Marks) (t : ℝ) (j : Fin 3)
    (v : Point 2) :
    Walk.differences (indices s) Z.N (Z.inlet s t v) Z.W (Z.fresh s j) (direction s j) =
      Z.column s t Prod.snd (Z.shifted j) v := by
  funext z
  rw [Walk.differences,Finset.sum_eq_single ((indices s).symm (0,j))]
  · rw [direction,ite_eq_left rfl,one_mul]
    simp only [Walk.letters,Walk.letter,Walk.edge,
      Equiv.apply_symm_apply,column,shifted,step]
    congr 1
    funext k
    cases k using Fin.cases with
    | zero => rw [Function.update_self]; rfl
    | succ k => simp [fresh]
  · intro k _ hk
    rw [direction,ite_eq_right hk,zero_mul]
  exact fun h => False.elim (h (Finset.mem_univ _))

theorem Fits.line_speed (h : Z.Fits l p d A B C) (s : Marks) (t : ℝ)
    (v : Point 2) (j : Fin 3) (u : ℝ) (k : Fin (s.length+2+1)) (a : Fin 3) :
    Tendsto (fun i => (Z.inlet s t (v+u • axis j) i k a:ℝ)/Z.N i -
      (Z.inlet s t (v+(0:ℝ) • axis j) i k a:ℝ)/Z.N i) l
      (𝓝 ((u-0)*direction s j ((indices s).symm (k,a)))) := by
  have he := (tendsto_pi_nhds.mp (h.inlet_limit s t (v+u • axis j) k) a).sub
    (tendsto_pi_nhds.mp (h.inlet_limit s t (v+(0:ℝ) • axis j) k) a)
  cases k using Fin.cases with
  | zero => simpa [scale,direction,axis,Pi.single_apply] using he
  | succ k => simpa [scale,direction] using he

def gradient (Z : Experiment ι) (V : Ultrafilter (ℝ × ι)) (s : Marks)
    (t : ℝ) (j : Fin 3) :=
  Z.response V s t Prod.snd (Z.shifted j)

theorem Fits.line (h : Z.Fits (U : Filter ι) p d A B C)
    (hb : Current.BoundedTwist) (hw : ∀ i, TestBound (Z.W i) 1)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hV : (V : Filter (ℝ × ι)) ≤ (𝓝[>] (0:ℝ)).curry (U : Filter ι))
    (hd : Distinct s) (hi : Within shell s) (ht : Z.RegularTime t)
    (j : Fin 3) (hv : v ∈ Z.free s t) :
    HasLineDerivAt ℝ (Z.field U s t j) (Z.gradient V s t j v) v (axis j) := by
  have hI : Tendsto Prod.snd (V : Filter (ℝ × ι)) (U : Filter ι) :=
    tendsto_snd.mono_left (hV.trans curry_le_prod)
  obtain ⟨K,hK,hk⟩ := h.shift_price hb hC hV j
  have he := h.column_limit hb hw hA hB hC hI ⟨4,K,hK,hk⟩ hd hi ht hv
  rw [← difference_first] at he
  let y := fun u : ℝ => v + u • axis j
  have hy : ∀ᶠ u in 𝓝 (0:ℝ), y u ∈ Z.free s t := by
    have hc : Continuous y := continuous_const.add (continuous_id.smul continuous_const)
    exact (hc.tendsto _).eventually ((Z.open_free s t).eventually_mem (by simpa [y] using hv))
  have hq : y 0 = v := by simp [y]
  have hx := Walk.affine (x := fun u => Z.inlet s t (y u)) (t := 0) hb h.grows hw
    (h.fresh_price hA hB hC s j) (hy.mono fun _ hu => h.inlet_clear hd hi ht hu)
    hV (indices s) (direction s j) (.of_forall fun u => h.line_speed s t v j u)
    (by rw [hq]; exact he : Tendsto _ _ (𝓝 (Z.gradient V s t j v)))
  have hn : Tendsto (fun z : ℝ × ι => z.1⁻¹) (V : Filter (ℝ × ι)) atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_fst.mono_left (hV.trans curry_le_prod))
  exact hx.derivative (G := fun u => Z.field U s t j (y u)) hn
    (hy.mono fun _ hu => (h.field_limit hb hw hA hB hC hd hi ht j hu).comp hI)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Experiment
end
