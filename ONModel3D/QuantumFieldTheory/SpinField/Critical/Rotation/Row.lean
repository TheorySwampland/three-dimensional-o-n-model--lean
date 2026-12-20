module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Chain
public import NonzeroQFT.InsertionEndpointGeometry
public import NonzeroQFT.InsertionDenseSeparation

/-! Identification of the midpoint rows and the two external blocks.
The geometry is independent of all component indices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open MeasureTheory Filter QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror)
open scoped InnerProductSpace

variable {N : ℕ+} {M : MomentFamily N} {K : Kernel N} {i : Fin 3}
  {h : Reflected M (coordinateFieldMirror i)} {k l : ℕ}
  {x : Config 2 k} {y : Config 2 l} {t : ℝ}

open ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
  (insertionPointCenters insertionPointCenters_castAdd insertionPointCenters_natAdd
    insertionPointCenters_pos)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (insertionEndpointCenter insertionEndpointCenter_time insertionEndpoint_gap_le_dist
    insertionRowCenter reflectedInsertionRow_endpoint_gap_le_dist)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
  (chainEmbedding chainEmbedding_apply_lt chainEmbedding_apply_ge
    mem_range_chainEmbedding_iff exists_pos_le_finite)

def row (i : Fin 3) (x : Config 2 k) (a : Fin k × Fin 2) : Point 2 :=
  if a.2 = 0 then (coordinateFieldMirror i).reflect (x a.1) else x a.1

def rowOrigin (i : Fin 3) (t : ℝ) (n : ℕ) : Point 2 :=
  ((1/2 - (n:ℝ))*t) • axis i

theorem norm_axis (i : Fin 3) : ‖axis i‖ = 1 := by simp [axis,Pi.norm_single]

theorem row_endpoint (i : Fin 3) (t : ℝ) (n : ℕ) (x : Config 2 k) (a : Fin k × Fin 2) :
    row i (insertionPointCenters i t n x) (Fin.natAdd n a.1,a.2) =
      insertionEndpointCenter i n t x a := by
  simp only [row,insertionEndpointCenter,insertionPointCenters_natAdd]

theorem row_middle (i : Fin 3) (t : ℝ) (n : ℕ) (x : Config 2 k) (q : Fin (2*n)) :
    row i (insertionPointCenters i t n x) (chainEmbedding n k q) =
      insertionRowCenter (rowOrigin i t n) (axis i) t q := by
  have hl (u : Fin n) :
      insertionPointCenters i t n x (Fin.castAdd k u) =
        (t/2) • axis i + ((u:ℝ)*t) • axis i := insertionPointCenters_castAdd i t n x u
  by_cases hq : q.val < n
  · let u : Fin n := ⟨n - 1 - q.val,by omega⟩
    have hu : (u:ℝ) = (n:ℝ) - 1 - q.val := by
      simp only [u,Nat.cast_sub (show q.val ≤ n-1 by omega),
        Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one]
    rw [chainEmbedding_apply_lt n k q hq]
    change row i (insertionPointCenters i t n x) (Fin.castAdd k u,0) = _
    simp only [row,ite_true,hl,map_add,map_smul,(axis_forward i).reflected,
      hu,insertionRowCenter,rowOrigin]
    module
  · have hq' := le_of_not_gt hq
    let u : Fin n := ⟨q.val - n,by omega⟩
    have hu : (u:ℝ) = (q.val:ℝ) - n := by simp only [u,Nat.cast_sub hq']
    rw [chainEmbedding_apply_ge n k q hq']
    change row i (insertionPointCenters i t n x) (Fin.castAdd k u,1) = _
    simp only [row,ite_eq_right (show (1:Fin 2) ≠ 0 by decide),hl,hu,insertionRowCenter,rowOrigin]
    module

theorem endpoint_index {n : ℕ} {a : Fin (n+k) × Fin 2}
    (ha : a ∉ Set.range (chainEmbedding n k)) :
    ∃ e : Fin k × Fin 2, a = (Fin.natAdd n e.1,e.2) := by
  have h₀ := a.1.isLt
  have hn := le_of_not_gt ((mem_range_chainEmbedding_iff n k a).not.mp ha)
  exact ⟨(⟨a.1.val - n,by omega⟩,a.2),Prod.ext
    (Fin.ext (by change a.1.val = n + (a.1.val-n); omega)) rfl⟩

/-- The pointwise lower bound at the first and last sites is uniform in
the number of inserted midpoints and their mesh. -/
theorem row_endpoint_gap (n : ℕ) {r ε : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hε : ε ≤ t/8) (hεr : ε ≤ r/4)
    (hx : ∀ j, r ≤ x j i) (hd : ∀ a b, a ≠ b → r ≤ dist (x a) (x b))
    {a b : Fin (n+k) × Fin 2} (ha : a ∉ Set.range (chainEmbedding n k)) (hb : b ≠ a)
    {z w : Point 2} (hz : dist z (row i (insertionPointCenters i t n x) a) ≤ ε)
    (hw : dist w (row i (insertionPointCenters i t n x) b) ≤ ε) :
    r/2 ≤ dist z w := by
  obtain ⟨u,rfl⟩ := endpoint_index ha
  rw [row_endpoint] at hz
  by_cases he : b ∈ Set.range (chainEmbedding n k)
  · obtain ⟨q,rfl⟩ := he
    rw [row_middle] at hw
    let π : Point 2 →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hπ : ‖π‖ ≤ 1 := π.opNorm_le_bound zero_le_one fun v => by
      simpa only [π,ContinuousLinearMap.proj_apply,one_mul] using norm_le_pi_norm v i
    have hside : π (insertionEndpointCenter i n t x u) ≤ -((n:ℝ)*t) - r ∨
        (n:ℝ)*t + r ≤ π (insertionEndpointCenter i n t x u) := by
      simp only [π,ContinuousLinearMap.proj_apply,insertionEndpointCenter_time]
      split
      · left; linarith [hx u.1]
      · right; linarith [hx u.1]
    have hg := reflectedInsertionRow_endpoint_gap_le_dist π hπ (axis i) (Pi.single_eq_same i 1)
      ht.le (q.cast (two_mul n)) hside (by
        simpa only [insertionRowCenter,Fin.val_cast,rowOrigin] using hw)
    have hdist := dist_triangle (insertionEndpointCenter i n t x u) z w
    rw [dist_comm _ z] at hdist
    linarith
  · obtain ⟨v,rfl⟩ := endpoint_index he
    rw [row_endpoint] at hw
    exact insertionEndpoint_gap_le_dist i n x ht.le hr.le hx hd hεr
      (show u ≠ v from fun e => hb (by rw [e])) hz hw

theorem Positive.clearance (hx : Positive i x) :
    ∃ r : ℝ, 0 < r ∧ (∀ j, r ≤ x j i) ∧ ∀ a b, a ≠ b → r ≤ dist (x a) (x b) := by
  obtain ⟨u,hu,h₁⟩ := exists_pos_le_finite hx.1
  let S := {p : Fin k × Fin k // p.1 ≠ p.2}
  have hs (p : S) : 0 < dist (x p.val.1) (x p.val.2) := by
    apply dist_pos.mpr
    exact (chart_injective (show x ∈ chart k from ⟨i,hx.2⟩)).ne p.property
  obtain ⟨v,hv,h₂⟩ := exists_pos_le_finite hs
  exact ⟨min u v,lt_min hu hv,fun j => (min_le_left _ _).trans (h₁ j),
    fun a b hab => (min_le_right _ _).trans (h₂ ⟨(a,b),hab⟩)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
