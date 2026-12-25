module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Word
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Residue.Move
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Residue.Shift

/-! The readings of residues as functions of the points: translations by lattice vectors,
a small change of the centre of one window, and measurability. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Metric Set
open Tensor (point corner norm_corner_le measurable_corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open QuantumFieldTheory.SpinField.Critical.Charge (coord continuous_coord)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {p q q' : Space} {ε : ℝ} {L R : ℕ}

theorem corner_point (hR : 1 ≤ R) (z : Site) : corner R (point R z) = z := by
  have hR' : (R:ℝ) ≠ 0 := by exact_mod_cast (by omega : R ≠ 0)
  funext a
  rw [corner,Tensor.point_apply,mul_div_cancel₀ _ hR',Int.floor_intCast]

theorem corner_add (hR : 1 ≤ R) (p : Space) (z : Site) :
    corner R (p + point R z) = z + corner R p := by
  have hR' : (R:ℝ) ≠ 0 := by exact_mod_cast (by omega : R ≠ 0)
  funext a
  rw [corner,PiLp.add_apply,Tensor.point_apply,mul_add,mul_div_cancel₀ _ hR',Int.floor_add_intCast,
    Pi.add_apply,add_comm]
  rfl

theorem sample_add (hR : 1 ≤ R) (hε : 0 < ε) (z : Site) (h : ‖q‖ + 2 * ε < L)
    (h' : ‖q + point R z‖ + 2 * ε < L) : sample R L (fun x => well ε (x - (q + point R z))) =
      (sample R L fun x => well ε (x - q)).mapDomain (z + ·) := by
  ext x
  have h1 := Finsupp.mapDomain_apply_of_injective (add_right_injective z)
    (sample R L fun x => well ε (x - q)) (x - z)
  simp only [add_sub_cancel] at h1
  rw [h1,sample_eq hR (well_ball hε h'),sample_eq hR (well_ball hε h),Tensor.point_sub]
  congr 2
  abel

theorem fork_translate (ht : IsTranslationInvariant ν) (hR : 1 ≤ R) (hε : 0 < ε) (z : Site)
    (p : Space) (h1 : ‖q‖ + 2 * ε < L) (h2 : ‖q + point R z‖ + 2 * ε < L)
    (h3 : ‖q'‖ + 2 * ε < L) (h4 : ‖q' + point R z‖ + 2 * ε < L) :
    fork i j ν L ε R (p + point R z) (q + point R z) (q' + point R z) =
      fork i j ν L ε R p q q' := by
  rw [fork,fork,read,read]
  refine Eq.trans ?_ (mean_push ht _ z)
  congr 1
  simp only [taken,Piece.well,Piece.atom,List.map_cons,List.map_nil,List.map_append,Atom.push,
    corner_add hR,sample_add hR hε z h1 h2,sample_add hR hε z h3 h4]

theorem link_translate (ht : IsTranslationInvariant ν) (hR : 1 ≤ R) (hε : 0 < ε) (z : Site)
    (h1 : ‖p‖ + 2 * ε < L) (h2 : ‖p + point R z‖ + 2 * ε < L)
    (h3 : ‖q‖ + 2 * ε < L) (h4 : ‖q + point R z‖ + 2 * ε < L) :
    link i j ν L ε R (p + point R z) (q + point R z) = link i j ν L ε R p q := by
  rw [link,link,read,read]
  refine Eq.trans ?_ (mean_push ht _ z)
  congr 1
  simp only [taken,Piece.well,Piece.atom,List.map_cons,List.map_nil,List.map_append,Atom.push,
    corner_add hR,sample_add hR hε z h1 h2,sample_add hR hε z h3 h4]

theorem corner_near (hR : 1 ≤ R) (h : corner R p = corner R q) : ‖p - q‖ ≤ 4 / R := by
  have h1 := norm_corner_le hR p
  have h2 := norm_corner_le hR q
  rw [h] at h1
  calc ‖p - q‖ = ‖(point R (corner R q) - q) - (point R (corner R q) - p)‖ := by congr 1; abel
    _ ≤ 2 / R + 2 / R := (norm_sub_le _ _).trans (add_le_add h2 h1)
    _ = 4 / R := by ring

/-- A family of labels is measurable together with the configuration. -/
def Steady {Ω : Type*} [MeasurableSpace Ω] (i j : Fin N)
    (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) (a : Ω → Piece) : Prop :=
  Measurable fun w : Ω × SpinConfiguration N => ((a w.1).atom R).value i j ν R w.2

theorem measurable_signed (s : Bool) : Measurable (signed s) := (continuous_signed s).measurable

theorem steady_pole {Ω : Type*} [MeasurableSpace Ω] (s : Bool) {f : Ω → Space} (hf : Measurable f) :
    Steady i j ν R fun w => .pole s (f w) := by
  have h1 : Measurable fun w : Site × SpinConfiguration N => coord i j (w.2 w.1) :=
    measurable_from_prod_countable_right fun x => (Growth.continuous_site i j x).measurable
  have h2 : Measurable fun w : Ω × SpinConfiguration N => coord i j (w.2 (corner R (f w.1))) :=
    h1.comp (((measurable_corner R).comp (hf.comp measurable_fst)).prodMk measurable_snd)
  exact ((measurable_signed s).comp (h2.pow_const 2)).div_const _

theorem steady_well {Ω : Type*} [MeasurableSpace Ω] (s : Bool) (L : ℕ) (ε : ℝ) {f : Ω → Space}
    (hf : Measurable f) : Steady i j ν R fun w => .well s L ε (f w) := by
  have h1 (w : Ω × SpinConfiguration N) : ((Piece.well s L ε (f w.1)).atom R).value i j ν R w.2 =
      ∑ x ∈ box (L * R), ((well ε (point R x - f w.1) / (R:ℝ)^3 : ℝ) : ℂ) *
        (signed s (coord i j (w.2 x)) / (Real.sqrt (axial i j ν R) : ℂ)) := wave_value _ _ _ _ _
  unfold Steady
  simp only [h1]
  refine Finset.measurable_sum _ fun x _ => Measurable.mul ?_ ?_
  · exact Complex.measurable_ofReal.comp (((continuous_well ε).measurable.comp
      (measurable_const.sub (hf.comp measurable_fst))).div_const _)
  · exact ((measurable_signed s).comp ((Growth.continuous_site i j x).measurable.comp measurable_snd)).div_const _

theorem measurable_read {Ω : Type*} [MeasurableSpace Ω] {W : List (Ω → Piece)}
    (h : ∀ a ∈ W, Steady i j ν R a) : Measurable fun w => read i j ν (W.map fun a => a w) R := by
  have h1 : Measurable fun w : Ω × SpinConfiguration N =>
      value i j ν R ((W.map fun a => a w.1).map (Piece.atom R)) w.2 := by
    induction W with
    | nil => simp [value]
    | cons a W ih =>
      have h2 := (h a List.mem_cons_self).mul (ih fun b hb => h b (List.mem_cons_of_mem _ hb))
      have h3 : (fun w : Ω × SpinConfiguration N => value i j ν R
          (((a :: W).map fun a => a w.1).map (Piece.atom R)) w.2) = _ :=
        funext fun w => show _ = ((a w.1).atom R).value i j ν R w.2 * value i j ν R
          ((W.map fun a => a w.1).map (Piece.atom R)) w.2 by simp only [value,List.map_cons,List.prod_cons]
      rw [h3]
      exact h2
  exact Complex.measurable_re.comp h1.stronglyMeasurable.integral_prod_right'.measurable

variable {Ω : Type*} [MeasurableSpace Ω] {f g k : Ω → Space}

theorem measurable_link (L : ℕ) (ε : ℝ) (R : ℕ) (hf : Measurable f) (hg : Measurable g) :
    Measurable fun w => link i j ν L ε R (f w) (g w) :=
  measurable_read (W := [fun w => .well false L ε (f w),fun w => .pole true (f w),
    fun w => .well true L ε (g w),fun w => .pole false (g w)]) (by
      simp only [List.forall_mem_cons,List.not_mem_nil,false_imp_iff,implies_true,and_true]
      exact ⟨steady_well _ _ _ hf,steady_pole _ hf,steady_well _ _ _ hg,steady_pole _ hg⟩)

theorem measurable_fork (L : ℕ) (ε : ℝ) (R : ℕ) (hk : Measurable k) (hf : Measurable f)
    (hg : Measurable g) : Measurable fun w => fork i j ν L ε R (k w) (f w) (g w) :=
  measurable_read (W := [fun w => .pole true (k w),fun w => .well true L ε (f w),
    fun w => .pole false (f w),fun w => .well true L ε (g w),fun w => .pole false (g w)]) (by
      simp only [List.forall_mem_cons,List.not_mem_nil,false_imp_iff,implies_true,and_true]
      exact ⟨steady_pole _ hk,steady_well _ _ _ hf,steady_pole _ hf,steady_well _ _ _ hg,
        steady_pole _ hg⟩)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
