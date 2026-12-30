module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wall.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Response

/-! A fixed word in the outer template is bounded against every
sequence of bounded incoming predictions. The bound need not be
uniform in the choice of the template word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Network
open Equator.Rigid (axialUnit)
open Network.Eliminate (Label sampleMesh low pointVector realize)
open Network.Eliminate.Wall (Test Outer row channel)
open scoped Topology Ring
open Network.Eliminate.Sample
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped RealInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {a : ℕ → Spacing} {Δ : ℝ}
    {u₁ v₁ u₂ v₂ R : ℝ} {κ : Type} [Fintype κ]
    {r : ℕ → ℕ} {z : ℕ → Spacing}
    {k h : ℕ → ℕ} {d K C D M q u : ℝ}
    {e : OrthonormalBasis κ ℝ (low Q Δ d)}
    {G : ℕ → κ → Outer} {g : space Q Δ →L[ℝ] low Q Δ d}
    {X : ∀ i, Test (r (k i))}

theorem bounded (hJ : Wall.Joint ν e r G g K C D q) (hk : Tendsto k atTop atTop)
    (hM : 0 < M) (hx : ∀ᶠ i in atTop, prediction (X i).val (r (k i)) ≤ M)
    (hu : K < u) (hh : Tendsto (fun i => (h i : ℝ) / r (k i)) atTop (𝓝 u)) :
    ∀ᶠ i in atTop, ‖row e ν (r (k i)) (G (k i)) (X i)‖ ≤ ‖g‖ * (C*M) + 1 := by
  by_contra hn
  obtain ⟨l,hl,hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
  obtain ⟨m,_,_,hw,ht,_⟩ := hJ (k ∘ l) (hk.comp hl) (fun i => X (l i)) M hM
    (hl.eventually hx) (h ∘ l) u hu (hh.comp hl)
  have he := g.le_of_opNorm_le_of_le le_rfl hw
  obtain ⟨i,hi⟩ := (ht.norm.eventually_lt_const (he.trans_lt (lt_add_one _))).exists
  exact hbad (m i) hi.le

theorem outer_single (hν : IsFreeBoundaryState betaChi ν)
    (b : Spacing) (Δ : ℝ) (w : Exterior) :
    outer hν b Δ (Finsupp.single w 1) = outerWord hν b Δ w.val := by
  classical
  apply Subtype.ext
  funext σ
  rw [outer_apply,Finset.univ_eq_attach,
    Finset.sum_attach _ (fun j => Finsupp.single w (1:ℝ) j * (outerWord hν b Δ j.val).val σ)]
  simp

theorem row_entry (i : κ) (n : ℕ) (Y : κ → Outer) (Z : Test n) :
    ⟪e i,row e ν n Y Z⟫ = ∫ σ, (Y i).val σ * Z.val σ ∂ν.toMeasure := by
  classical
  rw [Eliminate.Wall.row_apply,inner_sum,Finset.sum_eq_single i]
  · rw [real_inner_smul_right (e i) (e i),e.inner_eq_ite,ite_eq_left rfl,mul_one]
  · intro j _ hji
    rw [real_inner_smul_right (e i) (e j),e.inner_eq_ite,ite_eq_right (Ne.symm hji),mul_zero]
  simp

theorem word_bound [FiniteDimensional ℝ (low Q Δ d)] (hν : IsFreeBoundaryState betaChi ν)
    (hJ : ∀ Y : κ → Exterior →₀ ℝ, Wall.Joint ν e r
      (fun i j => outer hν (a i) Δ (Y j)) (realize e Y Q Δ).adjoint K C D q)
    (hk : Tendsto k atTop atTop) (hM : 0 < M)
    (hx : ∀ᶠ i in atTop, prediction (X i).val (r (k i)) ≤ M)
    (hu : K < u) (hh : Tendsto (fun i => (h i : ℝ) / r (k i)) atTop (𝓝 u))
    (j : κ) (w : Exterior) :
    IsBoundedUnder (· ≤ ·) atTop (fun i => ‖∫ σ, (outerWord hν (a (k i)) Δ w.val).val σ *
      (X i).val σ ∂ν.toMeasure‖) := by
  classical
  let Y := fun _ : κ => Finsupp.single w (1:ℝ)
  refine ⟨‖(realize e Y Q Δ).adjoint‖ * (C*M) + 1,eventually_map.mpr ?_⟩
  filter_upwards [bounded (hJ Y) hk hM hx hu hh] with i hi
  simp only [Y,outer_single] at hi ⊢
  rw [← row_entry (e := e) j _ (fun _ => outerWord hν (a (k i)) Δ w.val) (X i)]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [e.orthonormal.1,one_mul]
  exact hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short
end
