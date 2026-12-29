module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! A common translation and positive scaling preserve the geometric
constraints and the volume budget of a diagram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Normalize

open QFTInfra.Foundation Set

variable {s : Shape} {A B a : ℝ}

def point (a : ℝ) (b z : Point 2) : Point 2 := a • (z - b)

def data (ha : 0 < a) (b : Point 2) (x : Data s) : Data s :=
  (fun i => (point a b (x.1 i).1,
    ⟨a * (x.1 i).2.1.val, mul_pos ha (x.1 i).2.1.property⟩, (x.1 i).2.2),
   fun i => (point a b (x.2 i).1, ⟨a * (x.2 i).2.val, mul_pos ha (x.2 i).2.property⟩))

theorem center_data (ha : 0 < a) (b : Point 2) (x : Data s) (i : Node s) :
    center (data ha b x) i = point a b (center x i) := by
  cases i <;> rfl

theorem size_data (ha : 0 < a) (b : Point 2) (x : Data s) (i : Node s) :
    size B (data ha b x) i = a * size B x i := by
  cases i with
  | inl => rfl
  | inr k =>
    change (a * (x.2 k.1).2.val) * B ^ k.2.val = a * ((x.2 k.1).2.val * B ^ k.2.val)
    rw [mul_assoc]

theorem lower_data (ha : 0 < a) (b : Point 2) (x : Data s) (i : Node s) :
    lower A B (data ha b x) i = a * lower A B x i := by
  cases i with
  | inl => simp [lower]
  | inr k => simp only [lower, size_data, mul_div_assoc]

theorem upper_data (ha : 0 < a) (b : Point 2) (x : Data s) (i : Node s) :
    upper A B (data ha b x) i = a * upper A B x i := by
  simp only [upper, size_data]
  ring

theorem point_surjective (ha : 0 < a) (b : Point 2) : Function.Surjective (point a b) := by
  intro z
  refine ⟨a⁻¹ • z + b, ?_⟩
  rw [point, add_sub_cancel_right, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]

theorem radius_point_sub (ha : 0 < a) (b y z : Point 2) :
    radius (point a b y - point a b z) = a * radius (y - z) := by
  rw [point, point, ← smul_sub, show y - b - (z - b) = y - z by abel,
    Stress.Geometry.radius_smul ha.le]

theorem mem_region_data (ha : 0 < a) (b : Point 2) (x : Data s) (i : Node s) (z : Point 2) :
    point a b z ∈ region A B (data ha b x) i ↔ z ∈ region A B x i := by
  simp only [region, mem_ofPred_eq, lower_data, upper_data, center_data, radius_point_sub ha,
    mul_le_mul_iff_right₀ ha]

theorem mem_gap_data (ha : 0 < a) (b : Point 2) (x : Data s) (i : Chain s)
    (j : Fin (s.2.2 i)) (z : Point 2) :
    point a b z ∈ gap A B (data ha b x) i j ↔ z ∈ gap A B x i j := by
  change (upper A B (data ha b x) (.inr ⟨i, j.castSucc⟩) <
      radius (point a b z - point a b (x.2 i).1) ∧
    radius (point a b z - point a b (x.2 i).1) <
      lower A B (data ha b x) (.inr ⟨i, j.succ⟩)) ↔ _
  simp only [upper_data, lower_data, radius_point_sub ha, mul_lt_mul_iff_right₀ ha, gap, mem_ofPred_eq]

theorem valid_data (ha : 0 < a) (b : Point 2) {x : Data s} (hx : Valid A B x) :
    Valid A B (data ha b x) := by
  constructor
  · intro i j hij
    refine disjoint_left.mpr fun y hy hz => ?_
    obtain ⟨z, rfl⟩ := point_surjective ha b y
    exact disjoint_left.mp (hx.disjoint hij)
      ((mem_region_data ha b x i z).mp hy) ((mem_region_data ha b x j z).mp hz)
  · intro i j k
    refine disjoint_left.mpr fun y hy hz => ?_
    obtain ⟨z, rfl⟩ := point_surjective ha b y
    exact disjoint_left.mp (hx.empty i j k)
      ((mem_gap_data ha b x i j z).mp hy) ((mem_region_data ha b x k z).mp hz)

def transform (ha : 0 < a) (b : Point 2) (x : Drawing A B s) : Drawing A B s :=
  ⟨data ha b x.val, valid_data ha b x.property⟩

theorem diameter_data (ha : 0 < a) (b : Point 2) (x : Data s) :
    diameter B (data ha b x) = a * diameter B x := by
  unfold diameter
  have hc : center (data ha b x) = fun i => a • (center x i + -b) := by
    funext i
    rw [center_data, point, sub_eq_add_neg]
  have hs := funext (size_data (B := B) ha b x)
  rw [hc, hs, Volume.diameter_scale _ _ ha, Volume.diameter_translate]

theorem budget_data (ha : 0 < a) (b : Point 2) (x : Data s) :
    budget B (data ha b x) = budget B x := by
  have hc : center (data ha b x) = fun i => a • (center x i + -b) := by
    funext i
    rw [center_data, point, sub_eq_add_neg]
  have hs := funext (size_data (B := B) ha b x)
  have hd : 0 ≤ diameter B x := Volume.diameter_nonneg _ _
  unfold budget
  rw [diameter_data, hc, hs, Volume.omega_scale _ _ ha hd, Volume.omega_translate]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Normalize
end
