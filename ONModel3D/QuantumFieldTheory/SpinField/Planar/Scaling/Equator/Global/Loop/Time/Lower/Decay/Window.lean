module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Decay.Digit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Fit

/-! The separated unit windows use the actual digit mesh and reserve
positive room for recovery on the inner half-radius windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Decay

open Filter Metric MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open scoped Topology

variable {l : Filter ℕ} {V : Ultrafilter Light.Index} {t : ℕ → ℝ} {ω : ℕ → Circle × ℂ}
    {L ε : ℝ}

theorem separated_window (hL : 2 < L) :
    Disjoint (closedBall (0:ℂ) 1) (closedBall (L:ℂ) 1) := by
  apply Set.disjoint_left.mpr
  intro z hz hLz
  have ha := mem_closedBall.mp hz
  have hb := mem_closedBall.mp hLz
  have hc := dist_triangle (0:ℂ) z (L:ℂ)
  rw [dist_comm (0:ℂ) z,dist_zero_left,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by linarith : 0 < L)] at hc
  linarith only [ha,hb,hc,hL]

theorem separated_patch (hL : 2 < L) (i n : ℕ) :
    Disjoint (Contact.test t ω (ball (0:ℂ) 1) i n)
      (Contact.test t ω (ball (L:ℂ) 1) i n) := by
  have hd := (separated_window hL).mono ball_subset_closedBall ball_subset_closedBall
  have hg : Disjoint (magnify (Real.exp (t i)) (ball (0:ℂ) 1))
      (magnify (Real.exp (t i)) (ball (L:ℂ) 1)) :=
    Set.disjoint_image_image fun _ hx _ hy he =>
      Set.disjoint_left.mp hd hx
        ((smul_right_injective ℂ (Real.exp_pos _).ne' he).symm ▸ hy)
  exact sites_disjoint ((window_ball _ _).magnify (Real.exp_pos _))
    ((window_ball _ _).magnify (Real.exp_pos _))
    hg (ω i)

theorem half_window (z : ℂ) : closure (ball z (1/2)) ⊆ ball z 1 :=
  closure_ball_subset_closedBall.trans (closedBall_subset_ball (by norm_num))

theorem window_of_record (hV : (V : Filter Light.Index) ≤ Light.mesh l)
    (hL : 2 < L) (he : 0 < ε)
    (hr : ∀ᶠ i in l, ∀ᶠ n in atTop,
      Partition.info (Plane.record n) ∅ (Contact.test t ω (ball (0:ℂ) 1) i n)
        (Contact.test t ω (ball (L:ℂ) 1) i n) ≤ (ε/4)^2/54) :
    let P := Contact.test t ω (ball (0:ℂ) 1)
    let Q := Contact.test t ω (ball (L:ℂ) 1)
    (∀ᶠ i : Light.Index in V, P i.1 i.2.1 ∪ Q i.1 i.2.1 ⊆ Plane.layer i.2.1) ∧
      (∀ᶠ i : Light.Index in V, P.remove Q i.1 i.2.1 = Q i.1 i.2.1) ∧
      Splitting.CovBound V P Q ε := by
  intro P Q
  have hd : ∀ i n, Disjoint (P i n) (Q i n) := separated_patch hL
  have hf (i : ℕ) : ∀ᶠ n in atTop, P i n ∪ Q i n ⊆ Plane.layer n := by
    filter_upwards [Plane.Limit.eventually_layer (P i 0),Plane.Limit.eventually_layer (Q i 0)]
      with _ hP hQ
    exact Finset.union_subset hP hQ
  have hmesh : ∀ᶠ i : Light.Index in Light.mesh l, P i.1 i.2.1 ∪ Q i.1 i.2.1 ⊆ Plane.layer i.2.1 :=
    Light.eventually_mesh.mpr (.of_forall fun i => (hf i).mono fun _ hn => .of_forall fun _ => hn)
  refine ⟨hmesh.filter_mono hV, .of_forall fun i => ?_,?_⟩
  · exact Finset.sdiff_eq_self_of_disjoint (hd _ _).symm
  · apply Splitting.CovBound.filter_mono (m := (V : Filter Light.Index)) _ hV
    refine covariance_of_record he ?_
    filter_upwards [hr] with i hi
    filter_upwards [hi,hf i] with n hn hn'
    exact ⟨hd i n,hn',hn⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Decay
end
