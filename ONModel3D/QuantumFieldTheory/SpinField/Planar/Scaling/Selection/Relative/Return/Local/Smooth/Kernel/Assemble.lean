module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Geometry

/-! A family with values in a finite-dimensional space has a common
limit as soon as every scalar reading satisfies the grid estimates. The
limit inherits smoothness and the rapid error on the grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth

open Module Filter
open scoped Topology ContDiff

variable {q w : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (F : ℕ → Mesh q → E)

def assemble (w : ℕ) (x : Region q) : E :=
  ∑ j, Grid.limit w (fun n z => (finBasis ℝ E).coord j (F n z)) [] x • finBasis ℝ E j

def Assembles (w : ℕ) : Prop :=
  ∀ L : Dual ℝ E, Grid.Estimates w (separated q) (fun n z => L (F n z))

variable {F}

theorem Assembles.tendsto (h : Assembles F w) (hw : 1 < w) (L : Dual ℝ E)
    {x : Region q} (hx : x ∈ separated q) :
    Tendsto (fun n => L (F n (Grid.snap w n x))) atTop (𝓝 (L (assemble F w x))) := by
  let e := finBasis ℝ E
  have ht (j) : Tendsto (fun n => e.coord j (F n (Grid.snap w n x))) atTop
      (𝓝 (Grid.limit w (fun n z => e.coord j (F n z)) [] x)) := by
    have he := Grid.sample_tendsto hw open_separated (h (e.coord j)) [] hx
    simpa only [Grid.sample,Grid.normalized,Grid.strideDiff,List.length_nil,pow_zero,
      one_smul] using he
  have he := tendsto_finsetSum Finset.univ fun j _ => (ht j).mul_const (L (e j))
  convert he using 1
  · funext n
    conv_lhs => rw [← e.sum_repr (F n (Grid.snap w n x))]
    simp only [map_sum,map_smul,smul_eq_mul]
    rfl
  · congr 1
    rw [assemble,map_sum]
    simp only [map_smul,smul_eq_mul,e]

theorem Assembles.read (h : Assembles F w) (hw : 1 < w) (L : Dual ℝ E)
    {x : Region q} (hx : x ∈ separated q) :
    L (assemble F w x) = Grid.limit w (fun n z => L (F n z)) [] x := by
  apply tendsto_nhds_unique (h.tendsto hw L hx)
  have he := Grid.sample_tendsto hw open_separated (h L) [] hx
  simpa only [Grid.sample,Grid.normalized,Grid.strideDiff,List.length_nil,pow_zero,one_smul] using he

theorem Assembles.smooth (h : Assembles F w) (hw : 1 < w) (L : Dual ℝ E) :
    ContDiffOn ℝ ∞ (fun x => L (assemble F w x)) (separated q) :=
  (Grid.limit_contDiffOn hw open_separated (h L) []).congr fun _ hx => h.read hw L hx

theorem Assembles.rapid (h : Assembles F w) (hw : 1 < w) (L : Dual ℝ E)
    {K : Set (Region q)} (hK : IsCompact K) (hd : K ⊆ separated q) (N : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ z, Grid.point w n z ∈ K →
      |L (assemble F w (Grid.point w n z)) - L (F n z)| ≤ C*(Grid.mesh w n)^N := by
  obtain ⟨C,hC,hr⟩ := Grid.limit_grid_error hw open_separated (h L) hK hd (Nat.succ_pos N)
  refine ⟨C,hC,hr.mono fun n hn z hz => ?_⟩
  rw [h.read hw L (hd hz)]
  have hm := Grid.mesh_pos (zero_lt_one.trans hw) n
  have hm' : Grid.mesh w n ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hw.le))
  exact (hn z hz).trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hm.le hm' (Nat.le_succ N)) hC)

theorem assemble_ext {x : Region q} {e : E} (hF : Assembles F w) (hw : 1 < w)
    (hx : x ∈ separated q)
    (h : ∀ L : Dual ℝ E, Tendsto (fun n => L (F n (Grid.snap w n x))) atTop (𝓝 (L e))) :
    assemble F w x = e := by
  apply sub_eq_zero.mp
  rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro L
  rw [map_sub,sub_eq_zero]
  exact tendsto_nhds_unique (hF.tendsto hw L hx) (h L)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth
end
