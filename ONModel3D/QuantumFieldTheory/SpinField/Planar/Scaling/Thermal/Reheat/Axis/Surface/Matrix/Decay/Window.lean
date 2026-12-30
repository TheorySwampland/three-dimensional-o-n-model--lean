module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Decay.Variance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Decay.Window

/-! Small full-record information between remote unit disks passes
to every digit matrix on the common refinement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Decay

open Filter Matrix Metric MeasureTheory UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Equator.Loop.Time
open Lower.Decay (complex_bound real_of_information realCovariance separated_patch)
open scoped Topology Matrix.Norms.L2Operator

variable {b : ℕ → Length.Band} {l : Filter ℕ} {V : Ultrafilter Light.Index}
    {t : ℕ → ℝ} {ω : ℕ → Circle × ℂ} {L ε : ℝ}

theorem covBound_of_real {l : Filter Light.Index} {P Q : Light.Patch} {ε : ℝ}
    (h : ∀ᶠ i in l, ∀ (X : Matrix (P.space i) (P.space i) ℝ)
      (Y : Matrix ((P.remove Q).space i) ((P.remove Q).space i) ℝ), ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 →
      |realCovariance (Patch.joint b P Q i) X Y| ≤ ε) :
    CovBound b l P Q (4*ε) := by
  unfold CovBound
  exact h.mono fun _ hi X Y hX hY => complex_bound _ hi X Y hX hY

theorem covariance_of_record {l : Filter ℕ} {P Q : Light.Patch} {ε : ℝ} (he : 0 < ε)
    (h : ∀ᶠ i in l, ∀ᶠ n in atTop,
      Disjoint (P i n) (Q i n) ∧ P i n ∪ Q i n ⊆ Equator.Plane.layer n ∧
        Partition.info (record (b i) n) ∅ (P i n) (Q i n) ≤ (ε/4)^2/54) :
    CovBound b (Light.mesh l) P Q ε := by
  let η := ε/4
  have hη : 0 < η := div_pos he (by norm_num)
  have hs : 4*η = ε := by dsimp only [η]; ring
  rw [← hs]
  apply covBound_of_real
  apply Light.eventually_mesh.mpr
  filter_upwards [h] with i hi
  filter_upwards [hi] with n hn
  obtain ⟨hd,hfit,hinfo⟩ := hn
  have hl := Patch.limit (A := P) (C := Q) b i n hd
    (Finset.subset_union_left.trans hfit) (Finset.subset_union_right.trans hfit)
  have ht : Partition.info (record (b i) n) ∅ (P i n) (Q i n) < η^2/27 := by
    refine hinfo.trans_lt ?_
    change η^2/54 < η^2/27
    linarith only [sq_pos_of_pos hη]
  filter_upwards [hl.eventually_le_const ht] with k hk X Y hX hY
  exact real_of_information (Patch.joint b P Q (i,n,k)) (Patch.positive b _ _ _)
    (Patch.normalized b _ _ _) hη.le hk X Y hX hY

theorem window_of_record (hV : (V : Filter Light.Index) ≤ Light.mesh l)
    (hL : 2 < L) (he : 0 < ε)
    (hr : ∀ᶠ i in l, ∀ᶠ n in atTop,
      Partition.info (record (b i) n) ∅ (Lower.Contact.test t ω (ball (0:ℂ) 1) i n)
        (Lower.Contact.test t ω (ball (L:ℂ) 1) i n) ≤ (ε/4)^2/54) :
    let P := Lower.Contact.test t ω (ball (0:ℂ) 1)
    let Q := Lower.Contact.test t ω (ball (L:ℂ) 1)
    (∀ᶠ i : Light.Index in V, P i.1 i.2.1 ∪ Q i.1 i.2.1 ⊆ Equator.Plane.layer i.2.1) ∧
      (∀ᶠ i : Light.Index in V, P.remove Q i.1 i.2.1 = Q i.1 i.2.1) ∧
      CovBound b V P Q ε := by
  intro P Q
  have hd : ∀ i n, Disjoint (P i n) (Q i n) := separated_patch hL
  have hf (i : ℕ) : ∀ᶠ n in atTop, P i n ∪ Q i n ⊆ Equator.Plane.layer n := by
    filter_upwards [Equator.Plane.Limit.eventually_layer (P i 0),Equator.Plane.Limit.eventually_layer (Q i 0)]
      with _ hP hQ
    exact Finset.union_subset hP hQ
  have hmesh : ∀ᶠ i : Light.Index in Light.mesh l, P i.1 i.2.1 ∪ Q i.1 i.2.1 ⊆ Equator.Plane.layer i.2.1 :=
    Light.eventually_mesh.mpr (.of_forall fun i => (hf i).mono fun _ hn => .of_forall fun _ => hn)
  refine ⟨hmesh.filter_mono hV, .of_forall fun i => ?_,?_⟩
  · exact Finset.sdiff_eq_self_of_disjoint (hd _ _).symm
  · apply Filter.Eventually.filter_mono hV
    refine covariance_of_record he ?_
    filter_upwards [hr] with i hi
    filter_upwards [hi,hf i] with n hn hn'
    exact ⟨hd i n,hn',hn⟩

def Distant (b : ℕ → Length.Band) (t : ℕ → ℝ) (U : Ultrafilter ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 2 < L ∧ ∀ᶠ i in U, ∀ᶠ n in atTop,
    Partition.info (record (b i) n) ∅ (Lower.Contact.test t (fun _ => (1,0)) (ball (0:ℂ) 1) i n)
      (Lower.Contact.test t (fun _ => (1,0)) (ball (L:ℂ) 1) i n) ≤ ε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Decay
end
