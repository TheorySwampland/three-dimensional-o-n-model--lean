module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Port

/-! Admissible terms of a finite easy-plane graph, with a common
small scale and independent variables for all copies of the sources. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

namespace Term

variable {V κ : Type}

def Admissible : Term V → Prop
  | .edge _ _ A B => |B| ≤ A
  | .field .. => True
  | .plus _ p => 0 ≤ p
  | .minus _ q => 0 ≤ q

def cap : Term V → ℝ
  | .edge _ _ A _ => A
  | .field _ b => |b|
  | .plus .. | .minus .. => 0

def originValue : Term V → ℝ
  | .minus .. => 1
  | _ => 0

def slopeValue : Term V → ℝ
  | .plus .. => 1
  | _ => 0

def assign (G : κ → Term V) (v : Term V → ℝ) : Port κ → ℝ
  | .inl _ => 0
  | .inr k => v (G k)

theorem assign_nonneg (G : κ → Term V) {v : Term V → ℝ} (hv : ∀ t, 0 ≤ v t) :
    0 ≤ assign G v := by
  rintro (_|k)
  · exact le_rfl
  · exact hv (G k)

theorem origin_nonneg (G : κ → Term V) : 0 ≤ assign G originValue :=
  assign_nonneg G (by intro t; cases t <;> simp [originValue])

theorem slope_nonneg (G : κ → Term V) : 0 ≤ assign G slopeValue :=
  assign_nonneg G (by intro t; cases t <;> simp [slopeValue])

theorem scaled_triangle {A B s : ℝ} (h : |B| ≤ A) (hs : 0 ≤ s) (hp : s*A ≤ 1) :
    Triangle (1+s*B) (1-s*B) (2*s*A) := by
  have hl := mul_le_mul_of_nonneg_left (abs_le.mp h).1 hs
  have hu := mul_le_mul_of_nonneg_left (abs_le.mp h).2 hs
  constructor <;> linarith

variable [DecidableEq κ]

def external (s : ℝ) (k : κ) : Term V → Poly (Port κ)
  | .edge _ _ A B => bond (x k) (y k) (X k) (Y k) (1+s*B) (1-s*B) (2*s*A)
  | .field _ b => longField (x k) (y k) (1+s*b) (1-s*b)
  | .plus _ p => posSource (x k) (y k) (h k) (2*s*p)
  | .minus _ q => negSource (x k) (y k) (h k) (2*s*q)

theorem external_supported (s : ℝ) (k : κ) (t : Term V) :
    Supported (ports k) (external s k t) := by
  cases t with
  | edge => exact ((bond_supported _ _ _ _ _ _ _).mono (by simp [ports,Finset.insert_subset_iff]))
  | field => exact ((longField_supported _ _ _ _).mono (by simp [ports,Finset.insert_subset_iff]))
  | plus => exact ((posSource_supported _ _ _ _).mono (by simp [ports,Finset.insert_subset_iff]))
  | minus => exact ((negSource_supported _ _ _ _).mono (by simp [ports,Finset.insert_subset_iff]))

variable [Fintype κ]

theorem external_regular {s : ℝ} (hs : 0 ≤ s) (k : κ) {t : Term V}
    (ht : t.Admissible) (hp : s*t.cap ≤ 1) : Regular t.degree (external s k t) := by
  cases t with
  | edge i j A B => exact bond_regular (four k) (scaled_triangle ht hs hp)
  | field i b =>
    change s * |b| ≤ 1 at hp
    have ha := mul_le_mul_of_nonneg_left (le_abs_self b) hs
    have hb := mul_le_mul_of_nonneg_left (neg_le_abs b) hs
    exact longField_regular _ _ (by linarith) (by linarith)
  | plus i p =>
    change 0 ≤ p at ht
    exact posSource_regular _ _ _ (by positivity)
  | minus i q =>
    change 0 ≤ q at ht
    exact negSource_regular (four k).xy (by simp [h,x,pin]) (by simp [h,y,pin]) (by positivity)

variable (G : κ → Term V)

theorem assign_support (v : Term V → ℝ) :
    ∀ i ∉ (layout G).outer \ (diagram G).wires, assign G v i = 0 := by
  rintro (p|k) hi
  · rfl
  exact (hi (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
    ⟨k,Finset.mem_univ _,show h k ∈ ports k by simp [ports]⟩,h_not_wire G k⟩)).elim

theorem slots_at (k : κ) :
    ((diagram G).occurrence.filter (fun a => a.1 = k)) =
    if (G k).double then {(k,false),(k,true)} else {(k,false)} := by
  ext ⟨l,b⟩
  by_cases h : l = k
  · subst l
    cases b <;> cases he : (G k).double <;> simp [diagram,slots,he]
  · cases (G k).double <;> simp [diagram,slots,h]

theorem slots_bound : (diagram G).occurrence.card ≤ ∑ k, (G k).degree := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [slots_at]
  cases G k <;> simp [degree,double]

end Term

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end
