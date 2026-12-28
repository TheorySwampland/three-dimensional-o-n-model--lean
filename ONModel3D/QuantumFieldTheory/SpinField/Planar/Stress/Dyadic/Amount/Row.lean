module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Scale

/-!
# One row and its local subtable

Coordinate conversion puts both tables at the same origin in the
same units. The small table includes every report in the specified
ball around the root and the signal and velocity fields are preserved
by the canonical inclusion.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open NonGaussian

variable (N : Nets) (W : Grid.Window) (ν : Grid.Law) (r : ℕ) (ω : Sample) (k : Label)
    (S : Finset Label) (i : ↥S)

def focus : Finset Label := S ∩ N.cut ω i

def own : ↥(N.focus ω S i) :=
  ⟨i.val, Finset.mem_inter.mpr ⟨i.property,N.cut_self ω i⟩⟩

def includeFocus : ↥(N.focus ω S i) ↪ ↥S where
  toFun j := ⟨j.val,(Finset.mem_inter.mp j.property).1⟩
  inj' _ _ h := Subtype.ext (congrArg (fun x : ↥S => x.val) h)

def row : Grid.Table ↥S := Grid.recenter (N.survey W ν r ω k S i) i

def subrow : Grid.Table ↥(N.focus ω S i) :=
  N.row W ν r ω k (N.focus ω S i) (N.own ω S i)

theorem row_pos (j : ↥S) :
    (N.row W ν r ω k S i).pos j =
      (N.length k.1)⁻¹ • (N.point ω j - N.point ω i) := by
  simp only [row,Grid.recenter,survey,← sub_eq_add_neg,← smul_sub,
    sub_sub_sub_cancel_right]

theorem row_zero : (N.row W ν r ω k S i).pos (N.row W ν r ω k S i).root = 0 := by
  simp [row,Grid.recenter]

theorem range_includeFocus (j : ↥S) :
    j ∈ Set.range (N.includeFocus ω S i) ↔ j.val ∈ N.cut ω i := by
  constructor
  · rintro ⟨l, rfl⟩
    exact (Finset.mem_inter.mp l.property).2
  · intro hj
    exact ⟨⟨j.val,Finset.mem_inter.mpr ⟨j.property,hj⟩⟩,rfl⟩

theorem row_coverage (j : ↥S) :
    Critical.Interaction.radius ((N.row W ν r ω k S i).pos j -
      (N.row W ν r ω k S i).pos (N.row W ν r ω k S i).root) ≤ 100 * N.depth k.1 ↔
      j ∈ Set.range (N.includeFocus ω S i) := by
  rw [N.row_zero, sub_zero,N.row_pos,N.range_includeFocus,N.mem_cut,
    Geometry.interaction_radius,Geometry.radius_smul (inv_pos.mpr (N.length_pos _)).le,
    inv_mul_le_iff₀ (N.length_pos _), depth,mul_left_comm,
    mul_div_cancel₀ _ (N.length_pos _).ne']

theorem row_root (M : ℝ) (p : Part) :
    Grid.root ν M p (N.row W ν r ω k S i) =
      Grid.root ν M p (N.survey W ν r ω k S i) := by
  funext σ
  simp only [row,Grid.root,Grid.strain_recenter]
  rfl

variable {ν ω r k S}

theorem row_regular (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (r : ℕ) (ω : Sample) (k : Label) (S : Finset Label) (i : ↥S) :
    Grid.Regular ν r (rate N.k W) (budget N.k W) (N.row W ν r ω k S i) :=
  N.survey_regular W hν hc r ω k S i

theorem row_integrable (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (p : Part) (r : ℕ) (ω : Sample) (k : Label) (S : Finset Label) (i : ↥S) :
    Integrable (Grid.root ν (N.depth k.1) p (N.row W ν r ω k S i)) ν.toMeasure := by
  have h := N.row_regular W hν hc r ω k S i
  exact ((h.root_lp (rate_pos W _) (budget_one W _) (N.depth_one k.1) (p := 1)
    le_rfl (Or.inl rfl) p).1).integrable (by norm_num)

theorem localRead_eq (hν : IsFreeBoundaryState betaChi ν) (p : Part)
    (hr : 6 * N.reach ≤ r) (ha : N.anchor ω k = 0) (hs : S ⊆ N.larger.cut ω k) (i : ↥S) :
    N.localRead W ν p ω S i = Grid.centered ν
      (Grid.root ν (N.depth k.1) p (N.subrow W ν r ω k S i)) := by
  rw [subrow,N.row_root]
  exact N.read_survey W hν p hr ha (hs i.property) Finset.inter_subset_right
    (N.own ω S i).property

theorem localSum_eq_rows (hν : IsFreeBoundaryState betaChi ν) (p : Part)
    (hr : 6 * N.reach ≤ r) (ha : N.anchor ω k = 0) (hs : S ⊆ N.larger.cut ω k) :
    N.localSum W ν p ω S =
      ∑ i : ↥S, Grid.centered ν
        (Grid.root ν (N.depth k.1) p (N.subrow W ν r ω k S i)) := by
  rw [localSum,← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun i _ => N.localRead_eq W hν p hr ha hs i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
