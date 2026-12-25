module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam.Glue
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam.Positive
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam.Net

/-! The law of the tables of the records of a seam, plateau/seamfield.md. The signs of
charge one and two are measurable conditions on a table and hold for every record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam

open MeasureTheory MvPolynomial
open Duration (Window)
open StatisticalMechanics.LeeYang (partition)
open scoped ComplexConjugate NNReal

theorem continuous_read (W : Word) : Continuous fun A : Table => read A W := by
  simp only [read_eq]
  exact continuous_finsetSum _ fun m _ => continuous_const.mul (continuous_apply m)

theorem continuous_level (P D : Window) (n : ℕ) : Continuous fun A : Table => level A P D n := by
  match n with
  | 0 => exact continuous_read _
  | 1 => exact (continuous_read _).div_const _
  | n + 2 => exact (continuous_read _).div_const _

theorem continuous_tilt (P q D : Window) (n : ℕ) :
    Continuous fun A : Table => tilt A P q D n := by
  match n with
  | 0 => exact continuous_read _
  | 1 => exact continuous_read _
  | n + 2 => exact (continuous_read _).div_const _

theorem measurableSet_net (S : Set Site) : MeasurableSet {A : Table | IsNet S A} := by
  have h1 : MeasurableSet {A : Table | ∀ x ∈ S, 0 < read A (X (x, false))} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun _ =>
      measurableSet_lt measurable_const (measurable_read _)
  have h2 : IsClosed {A : Table | ∀ P D : Window, 0 ≤ P → ↑P.support ⊆ S → ↑D.support ⊆ S →
      level A P D 2 * level A P D 0 ≤ level A P D 1 ^ 2} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun P => isClosed_iInter fun D => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le
        ((continuous_level P D 2).mul (continuous_level P D 0)) ((continuous_level P D 1).pow 2)
  have h3 : IsClosed {A : Table | ∀ P q D : Window, 0 ≤ P → 0 ≤ q → ↑P.support ⊆ S →
      ↑q.support ⊆ S → ↑D.support ⊆ S →
      tilt A P q D 2 * level A P D 0 ^ 2 - 2 * tilt A P q D 1 * level A P D 1 * level A P D 0 -
        tilt A P q D 0 * level A P D 2 * level A P D 0 +
          2 * tilt A P q D 0 * level A P D 1 ^ 2 ≤ 0} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun P => isClosed_iInter fun q => isClosed_iInter fun D =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le ?_ continuous_const
    have l := continuous_level P D
    have t := continuous_tilt P q D
    exact ((((t 2).mul ((l 0).pow 2)).sub (((continuous_const.mul (t 1)).mul (l 1)).mul
      (l 0))).sub (((t 0).mul (l 2)).mul (l 0))).add
        ((continuous_const.mul (t 0)).mul ((l 1).pow 2))
  convert (h1.inter h2.measurableSet).inter h3.measurableSet using 1
  ext A
  exact ⟨fun h => ⟨⟨h.pos, h.curvature⟩, h.response⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

theorem measurableSet_pair (S : Set Site) : MeasurableSet {A : Table | IsPair S A} := by
  have h1 : IsClosed {A : Table | ∀ f h : Window, 0 ≤ f → 0 ≤ h → ↑f.support ⊆ S →
      ↑h.support ⊆ S → 0 ≤ read A (leg f * leg h)} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun f => isClosed_iInter fun h => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_read _)
  have h2 : IsClosed {A : Table | ∀ f h : Window, 0 ≤ h → ↑f.support ⊆ S → ↑h.support ⊆ S →
      read A (leg f ^ 2) * read A (leg h ^ 2) ≤ read A (leg f * leg h) ^ 2} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun f => isClosed_iInter fun h => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le
        ((continuous_read _).mul (continuous_read _)) ((continuous_read _).pow 2)
  convert h1.measurableSet.inter h2.measurableSet using 1
  ext A
  exact ⟨fun h => ⟨h.nonneg, h.reverse⟩, fun h => ⟨h.1, h.2⟩⟩

theorem measurableSet_zero (S : Set Site) :
    MeasurableSet {A : Table | ∀ W, Graded S 1 W → read A W = 0} := by
  simp only [Set.ofPred_forall]
  exact (isClosed_iInter fun W => isClosed_iInter fun _ =>
    isClosed_eq (continuous_read W) continuous_const).measurableSet

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+} {i j : Fin N}
  {u v : E → I} {J : E → ℝ} {b : I → ℝ≥0} {ρ : Site → I} {κ : ℝ}

theorem read_eq_half (hij : i ≠ j) (W : Word) (q : Record I N) :
    read (record i j u v J b ρ κ q) W = κ * (half i j u v J b ρ W q).re := by
  have h := congrArg Complex.re (read_record (u := u) (v := v) (J := J) (b := b) (ρ := ρ)
    (κ := κ) hij W q)
  rwa [Complex.ofReal_re, Complex.re_ofReal_mul] at h

theorem measurable_record (hij : i ≠ j) (u v : E → I) (J : E → ℝ) (b : I → ℝ≥0) (ρ : Site → I)
    (κ : ℝ) : Measurable (record (N := N) i j u v J b ρ κ) := by
  refine measurable_pi_iff.mpr fun m => ?_
  have h (q : Record I N) : record i j u v J b ρ κ q m =
      κ * (half i j u v J b ρ (monomial m 1) q).re := by
    rw [← read_monomial (record i j u v J b ρ κ q) m, read_eq_half hij]
  simp only [h]
  exact (Complex.measurable_re.comp (measurable_half i j u v J b ρ _)).const_mul κ

/-- The law of the tables of a seam. -/
def tables (i j : Fin N) (u v : E → I) (J : E → ℝ) (b : I → ℝ≥0) (ρ : Site → I) (κ : ℝ) :
    Measure Table := (law N b).map (record i j u v J b ρ κ)

theorem probability_tables (hij : i ≠ j) :
    IsProbabilityMeasure (tables i j u v J b ρ κ) := by
  constructor
  rw [tables, Measure.map_apply (measurable_record hij u v J b ρ κ) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

theorem square_tables (hij : i ≠ j) (W : Word) :
    MemLp (fun A => read A W) 2 (tables i j u v J b ρ κ) := by
  refine (memLp_map_measure_iff (measurable_read W).aestronglyMeasurable
    (measurable_record hij u v J b ρ κ).aemeasurable).mpr ?_
  have h := ((memLp_half (N := N) hij u v J b ρ W).re).const_mul κ
  have he : (fun A => read A W) ∘ record i j u v J b ρ κ =
      fun q => κ * RCLike.re (half i j u v J b ρ W q) := funext fun q => read_eq_half hij W q
  rw [he]
  exact h

variable [Nonempty I] (hij : i ≠ j) (hJ : ∀ e, 0 < J e) (hc : ∀ x y, Relation.ReflTransGen (Bonded u v) x y)
  (hκ : 0 < κ)
include hij hJ hc hκ

theorem record_net (S : Set Site) (q : Record I N) :
    IsNet S (record i j u v J b ρ κ q) ∨
      ∀ W, Graded S 1 W → read (record i j u v J b ρ κ q) W = 0 := by
  have hs := isSystem_energy (u := u) (v := v) hij hJ hc (fun x => (b x).coe_nonneg) q.1
  have hp : 0 < κ * partition (energy i j u v J (fun x => b x) q.1) :=
    mul_pos hκ (LeeYang.partition_pos (continuous_energy i j u v J _ q.1))
  by_cases hn : (load q.2 true).card = (load q.2 false).card + 1
  · exact .inl (hs.net hp hn S)
  · exact .inr fun W hW => hs.turned.read_zero hW.charge (by omega)

theorem record_tables (S : Set Site) : ∀ᵐ A ∂tables i j u v J b ρ κ, IsNet S A ∨
    ∀ W, Graded S 1 W → read A W = 0 :=
  (ae_map_iff (measurable_record hij u v J b ρ κ).aemeasurable
    ((measurableSet_net S).union (measurableSet_zero S))).mpr
      (.of_forall fun q => record_net hij hJ hc hκ S q)

theorem pair_tables (S : Set Site) : ∀ᵐ A ∂tables i j u v J b ρ κ, IsPair S A := by
  refine (ae_map_iff (measurable_record hij u v J b ρ κ).aemeasurable
    (measurableSet_pair S)).mpr (.of_forall fun q => ?_)
  exact (isSystem_energy (u := u) (v := v) hij hJ hc (fun x => (b x).coe_nonneg) q.1).pair
    (mul_pos hκ (LeeYang.partition_pos (continuous_energy i j u v J _ q.1))) _ _ S

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam
end
