module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Label.Volume.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Code.Compose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Redraw.Block

/-! # Uniform trace-test error in the fixed digit space -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Label.Volume

open Filter Matrix MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open scoped Topology
open NonGaussian (betaChi)

section Matrix

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

private theorem close_entries (M N : Matrix (A × B) (A × B) ℝ) :
    Channel.Close (∑ x, ∑ y, |M x y - N x y|) M N := by
  let e := (Equiv.prodPUnit A).prodCongr (Equiv.prodPUnit B)
  have he (M : Matrix (A × B) (A × B) ℝ) :
      Matrix.reindex e e (Redraw.block (fun _ : PUnit.{1} × PUnit.{1} => M)) = M := by
    ext ⟨a,b⟩ ⟨c,d⟩
    simp [e, Matrix.reindex_apply, Redraw.block_apply]
  have hsum (c : ℝ) : (∑ _ : PUnit.{1} × PUnit.{1}, c) = c := by simp
  have hn : 0 ≤ ∑ _ : PUnit.{1} × PUnit.{1}, ∑ x, ∑ y, |M x y - N x y| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h := (Redraw.block_close (fun _ : PUnit.{1} × PUnit.{1} => M) (fun _ => N)).map hn (Channel.ofEquiv e)
  rw [hsum (∑ x : A × B, ∑ y : A × B, |M x y - N x y|)] at h
  simpa only [Channel.map_ofEquiv, he] using h

theorem eventually_close_of_tendsto {ι : Type*} {l : Filter ι}
    {M : ι → Matrix (A × B) (A × B) ℝ} {N : Matrix (A × B) (A × B) ℝ}
    (h : Tendsto M l (𝓝 N)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, Channel.Close ε (M i) N := by
  have hEntry (x y : A × B) : Tendsto (fun i => |M i x y - N x y|) l (𝓝 0) := by
    have h' := ((continuous_id.matrix_elem x y).tendsto N).comp h
    simpa only [Function.comp_apply, id_eq, sub_self, abs_zero] using (h'.sub_const (N x y)).abs
  have hsum := tendsto_finsetSum Finset.univ (fun x _ =>
    tendsto_finsetSum Finset.univ (fun y _ => hEntry x y))
  simp only [Finset.sum_const_zero] at hsum
  exact (hsum.eventually_lt_const hε).mono fun i hi => (close_entries (M i) N).mono hi.le

end Matrix

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s t : Finset Plane.Bit}

theorem close_of_exhaust (hν : IsFreeBoundaryState betaChi ν) (hd : Disjoint s t)
    {D : ℕ × ℕ → Finset Plane.Bit}
    (hD : ∀ᶠ n in atTop, ∀ k : ℕ, ∀ᶠ m in atTop, Plane.block k (Plane.layer n) ⊆ D (n,m))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in (atTop : Filter ℕ).curry atTop,
      Channel.Close ε (Mutual.finiteJoint (Plane.data (Plane.sample i.1)) (D i) hd)
        (Mutual.localJoint (Plane.data ν) hd) :=
  eventually_close_of_tendsto (joint_of_exhaust hν hd hD) hε

theorem close (hν : IsFreeBoundaryState betaChi ν) (hd : Disjoint s t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i : ℕ × ℕ in (atTop : Filter ℕ).curry atTop,
      Channel.Close ε (Mutual.finiteJoint (Plane.data (Plane.sample i.1))
        (Plane.block i.2 (Plane.layer i.1)) hd) (Mutual.localJoint (Plane.data ν) hd) :=
  eventually_close_of_tendsto (joint hν hd) hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Label.Volume
end
