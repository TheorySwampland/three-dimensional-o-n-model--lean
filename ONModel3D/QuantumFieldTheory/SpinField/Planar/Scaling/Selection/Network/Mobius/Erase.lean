module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Zoom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Subtraction of finitely many inner tables with coefficients read
outside. On the radial vectors this is the algebraic remainder, and the
common price of all images grows by a fixed factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Metric
open Stress (magneticExtension)
open Stress.Insertion.Radial (Space)
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Uniqueness.Rank.Radial.Projection (combine)
open Eliminate (Label pointVector realize realize_apply)
open scoped InnerProductSpace

namespace Table

variable {a b r M N Δ : ℝ} {Q : FieldLaw 2} {X : Table}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {F : LatticeFamily} {p : RealTest}

def points (w : Label a b) : Finset (Fin 2 × Point 2) := by
  classical
  exact Finset.univ.image fun i => (w.val.label i,w.val.point i)

def ofLabel (w : Label a b) : Table := word (points w)

theorem mem_points {w : Label a b} {v : Fin 2 × Point 2} (hv : v ∈ points w) :
    ∃ i, v = (w.val.label i,w.val.point i) := by
  classical
  obtain ⟨i,_,he⟩ := Finset.mem_image.mp hv
  exact ⟨i,he.symm⟩

theorem points_inner (hb : b ≤ r) (w : Label a b) : ∀ v ∈ points w, v.2 ∈ Inner 0 r := by
  intro v hv
  obtain ⟨i,rfl⟩ := mem_points hv
  refine ⟨w.val.nonzero i,?_⟩
  change radius (w.val.point i - 0) < r
  rw [sub_zero]
  exact (w.property i).2.trans_le hb

theorem points_injective (w : Label a b) :
    Set.InjOn Prod.snd (points w : Set (Fin 2 × Point 2)) := by
  intro v hv u hu he
  obtain ⟨i,rfl⟩ := mem_points hv
  obtain ⟨j,rfl⟩ := mem_points hu
  rw [w.val.distinct he]

theorem clean_label (hb : b ≤ r) (w : Label a b) : ofLabel w ∈ Clean (Inner 0 r) :=
  clean_word (points_inner hb w) (points_injective w)

theorem state_label (hK : (magneticExtension (normalizedKernel Q)).IsConformal fun _ => Δ)
    (hb : b ≤ 1) (w : Label a b) :
    state (normalizedKernel Q) Δ (ofLabel w) = pointVector Q Δ w := by
  classical
  let e : Fin w.val.length ≃ points w := Equiv.ofBijective
    (fun i => ⟨(w.val.label i,w.val.point i),Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    ⟨fun i j h => w.val.distinct (congrArg (fun v => v.val.2) h),fun ⟨v,hv⟩ => by
      obtain ⟨i,rfl⟩ := mem_points hv
      exact ⟨i,rfl⟩⟩
  rw [ofLabel,← state_enum hK (points_inner hb w) (points_injective w) e]
  exact (Stress.Insertion.Radial.vector_eq_state _ _ w.val).symm

/-- A finite table of labels. -/
def tab (c : Label a b →₀ ℝ) : Table := c.sum fun w t => t • ofLabel w

theorem clean_tab (hb : b ≤ r) (c : Label a b →₀ ℝ) : tab c ∈ Clean (Inner 0 r) :=
  Submodule.sum_mem _ fun w _ => Submodule.smul_mem _ _ (clean_label hb w)

theorem state_tab (hK : (magneticExtension (normalizedKernel Q)).IsConformal fun _ => Δ)
    (hb : b ≤ 1) (c : Label a b →₀ ℝ) :
    state (normalizedKernel Q) Δ (tab c) = combine (pointVector Q Δ) c := by
  rw [tab,Finsupp.sum,map_sum,combine,Finsupp.sum]
  exact Finset.sum_congr rfl fun w _ => by rw [map_smul,state_label hK hb]

variable {W : Submodule ℝ (space Q Δ)} {κ : Type} [Fintype κ] (e : OrthonormalBasis κ ℝ W)

/-- Subtract the inner tables whose coefficients are read outside. -/
def erase (c : κ → Label a b →₀ ℝ) (G : space Q Δ →L[ℝ] W) (X : Table) : Table :=
  X - ∑ i, ⟪e i,G (state (normalizedKernel Q) Δ X)⟫_ℝ • tab (c i)

theorem clean_erase (hb : b ≤ r) (c : κ → Label a b →₀ ℝ) (G : space Q Δ →L[ℝ] W)
    (hX : X ∈ Clean (Inner 0 r)) : erase e c G X ∈ Clean (Inner 0 r) :=
  sub_mem hX (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (clean_tab hb (c i)))

theorem state_erase (hK : (magneticExtension (normalizedKernel Q)).IsConformal fun _ => Δ)
    (hb : b ≤ 1) (c : κ → Label a b →₀ ℝ) (g : space Q Δ →L[ℝ] W) (D : W →L[ℝ] W) (X : Table) :
    state (normalizedKernel Q) Δ (erase e c (D.comp g) X) =
      Renew.remainder (realize e c Q Δ) g D (state (normalizedKernel Q) Δ X) := by
  rw [erase,map_sub,map_sum]
  change _ = _ - realize e c Q Δ (D (g _))
  rw [realize_apply]
  refine congrArg (_ - ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul,state_tab hK hb]
  rfl

theorem Moved.nonneg {T : Table} {c : Point 2} (h : Moved hν F p Q Δ T c r M) (hr : 0 < r)
    (hQ : Q ∈ clusterLaws ν F p) : 0 ≤ M := by
  have hρ : 0 < 1024*r := by positivity
  have hσ : (1:ℝ)^2 = 1 := one_pow 2
  have hf : Far (face c (1024*r) 1 hρ) c r 1024 :=
    ⟨hr,by norm_num,by rw [face_pole hρ hσ]⟩
  refine (h _ (face_center hρ hσ) hf).nonneg hQ ?_
  rw [face_weight hρ hσ,one_mul]
  positivity

/-- The common price after the subtraction. -/
theorem Moved.erase (hX : Moved hν F p Q Δ X 0 r M) {c : κ → Label a b →₀ ℝ} {A : κ → ℝ}
    (hc : ∀ i, Moved hν F p Q Δ (tab (c i)) 0 r (A i)) (hr : 0 < r)
    (hQ : Q ∈ clusterLaws ν F p) {G : space Q Δ →L[ℝ] W} (hG : ‖G‖ ≤ 4)
    (hN : ‖state (normalizedKernel Q) Δ X‖ ≤ N) :
    Moved hν F p Q Δ (Table.erase e c G X) 0 r (M + 4*N * ∑ i, A i) := by
  classical
  have hA (i) : 0 ≤ A i := (hc i).nonneg hr hQ
  have hcoef (i) : |(-1) * ⟪e i,G (state (normalizedKernel Q) Δ X)⟫_ℝ| ≤ 4*N := by
    rw [abs_mul,abs_neg,abs_one,one_mul]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [e.orthonormal.1,one_mul]
    exact (G.le_opNorm _).trans (mul_le_mul hG hN (norm_nonneg _) (by norm_num))
  have hs (s : Finset κ) : Moved hν F p Q Δ
      (∑ i ∈ s, ((-1) * ⟪e i,G (state (normalizedKernel Q) Δ X)⟫_ℝ) • tab (c i)) 0 r
        (∑ i ∈ s, 4*N * A i) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using Moved.zero
    | insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi]
      exact (((hc i).smul _).mono (mul_le_mul_of_nonneg_right (hcoef i) (hA i))).add ih
  have h := hX.add (hs Finset.univ)
  rw [← Finset.mul_sum] at h
  have he : Table.erase e c G X = X +
      ∑ i, ((-1) * ⟪e i,G (state (normalizedKernel Q) Δ X)⟫_ℝ) • tab (c i) := by
    rw [Table.erase,sub_eq_add_neg,← Finset.sum_neg_distrib]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [neg_one_mul,neg_smul]
  rwa [he]

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius
end
