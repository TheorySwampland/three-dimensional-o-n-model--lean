module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Wide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Identity

/-!
# Tables before and after insertion in the enlarged region

The two systems are expressed in the same coordinates, including their
velocity units. The old system has an arbitrary root until the sum over
all possible roots is taken.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open NonGaussian

variable (N : Nets) (W : Grid.Window) (ν : Grid.Law) (r : ℕ) (ω : Sample) (k : Label)

/-- A table with a freely specified reference mark k, which need not
belong to the selected set of reports. -/
def survey (S : Finset Label) (j : ↥S) : Grid.Table ↥S where
  root := j
  pos i := (N.length k.1)⁻¹ • (N.point ω i - N.point ω k)
  signal u := W.channel ν r N.k (N.length u.1.val.1) ω.1 (N.height ω u.1)
    (N.point ω u.1) none u.2
  velocity i b a := N.factor k i b •
    W.channel ν r N.k (N.length i.val.1) ω.1 (N.height ω i) (N.point ω i) (some b) a

def patchTable : Grid.Table ↥(N.patch ω k) :=
  N.survey W ν r ω k _ ⟨_, (N.patch_nonempty ω k).choose_spec⟩

def largeTable : Grid.Table ↥(insert k (N.patch ω k)) :=
  N.survey W ν r ω k _ (N.insertEquiv ω k none)

theorem mark_zero : (N.largeTable W ν r ω k).pos (N.insertEquiv ω k none) = 0 := by
  change (N.length k.1)⁻¹ • (N.point ω k - N.point ω k) = 0
  rw [sub_self,smul_zero]

theorem patch_pos (j : ↥(N.patch ω k)) :
    (N.patchTable W ν r ω k).pos j =
      (N.largeTable W ν r ω k).pos (N.insertEquiv ω k (some j)) := rfl

theorem patch_signal (j : ↥(N.patch ω k)) (a : Fin 2) :
    (N.patchTable W ν r ω k).signal (j,a) =
      (N.largeTable W ν r ω k).signal (N.insertEquiv ω k (some j),a) := rfl

theorem patch_velocity (j : ↥(N.patch ω k)) (b : Posterior.Axis) (a : Fin 2) :
    (N.patchTable W ν r ω k).velocity j b a =
      (N.largeTable W ν r ω k).velocity (N.insertEquiv ω k (some j)) b a := rfl

variable {ν r ω k} {S : Finset Label} {j : ↥S}

theorem survey_regular (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (r : ℕ) (ω : Sample) (k : Label) (S : Finset Label) (j : ↥S) :
    Grid.Regular ν r (rate N.k W) (budget N.k W)
      (Grid.recenter (N.survey W ν r ω k S j) j) := by
  have h := N.regular_located W hν hc ω k (insert k S) (Finset.mem_insert_self _ _) r (N.point ω)
  let e : ↥S → ↥(insert k S) := fun i => ⟨i.val, Finset.mem_insert_of_mem i.property⟩
  refine ⟨by simp [Grid.recenter], fun u => h.support (e u.1,u.2),
    fun μ hμ u => h.signal μ hμ (e u.1,u.2), fun i b a => h.velocity (e i) b a⟩

theorem survey_bound (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (r : ℕ) (ω : Sample) (k : Label) (S : Finset Label) (j : ↥S) :
    let T := N.survey W ν r ω k S j
    (∀ u, IsBoundedObservable (T.signal u)) ∧
      (∀ i b a, IsBoundedObservable (T.velocity i b a)) ∧
      (∀ u, DependsOn (T.signal u) (box r : Set Site)) := by
  have h := N.survey_regular W hν hc r ω k S j
  refine ⟨fun u => ⟨(h.signal ν (Or.inl rfl) u).measurable, _,
    W.channel_bound ν r (by linarith [N.hk] : 1 ≤ (N.k : ℝ)) (N.length u.1.val.1)
      ω.1 (N.height_le ω u.1) (N.point ω u.1) none u.2⟩, ?_, h.support⟩
  intro i b a
  refine ⟨(h.velocity i b a).measurable, |N.factor k i b| *
    ((box r).card * (W.price N.k * Grid.normalization ν (N.length i.val.1))), ?_⟩
  intro σ
  simp only [survey,Pi.smul_apply,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (W.channel_bound ν r
    (by linarith [N.hk] : 1 ≤ (N.k : ℝ)) (N.length i.val.1) ω.1
    (N.height_le ω i) (N.point ω i) (some b) a σ) (abs_nonneg _)

theorem survey_radius (ν : Grid.Law) (r : ℕ) (hs : S ⊆ N.larger.cut ω k)
    (j i : ↥S) :
    radius ((N.survey W ν r ω k S j).pos i) ≤ 500 * N.depth k.1 := by
  rw [survey, Geometry.radius_smul (inv_pos.mpr (N.length_pos k.1)).le,
    inv_mul_le_iff₀ (N.length_pos k.1)]
  have hh := N.larger_mem.mp (hs i.property)
  exact hh.trans_eq (by rw [depth, mul_left_comm, mul_div_cancel₀ _ (N.length_pos _).ne'])

theorem fullRead_eq (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable) (p : Part)
    (r : ℕ) (ω : Sample) (k : Label) (S : Finset Label) (j : ↥S) :
    Grid.centered ν (Chain.fullRead (N.survey W ν r ω k S j) ν (N.depth k.1) p) =
      ∑ i : ↥S, Grid.centered ν (Grid.root ν (N.depth k.1) p (N.survey W ν r ω k S i)) := by
  obtain ⟨hS,hV,hs⟩ := N.survey_bound W hν hc r ω k S j
  exact Chain.fullRead_centered (T := N.survey W ν r ω k S j) ν p
    (N.depth_one k.1) hS hV hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
