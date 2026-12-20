module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.ReadFactor

/-! The complementary dictionary for a longitudinal field and a pair of
sources. Only the first source uses the ray parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

open scoped ComplexConjugate

def bondEnergy (A B : ℝ) (u v : Rotor) : ℝ :=
  A * (complexSpin u * conj (complexSpin v)).re + B * axis u * axis v

namespace Term

variable {V κ : Type}

def reading (t : ℝ) (ω : V → Rotor) : Term V → ℂ
  | .edge i j A B => bondEnergy A B (ω i) (ω j)
  | .field i b => b * axis (ω i)
  | .plus i p => (t : ℂ) * p * complexSpin (ω i)
  | .minus i q => (q : ℂ) * conj (complexSpin (ω i))

theorem continuous_reading (t : ℝ) (g : Term V) : Continuous (fun ω => reading t ω g) := by
  have h (i : V) := continuous_complexSpin.comp (continuous_apply (A := fun _ : V => Rotor) i)
  have a (i : V) := continuous_axis.comp (continuous_apply (A := fun _ : V => Rotor) i)
  simp only [Function.comp_def] at h a
  cases g <;> simp only [reading,bondEnergy] <;> fun_prop

variable [DecidableEq κ] [Fintype κ] (G : κ → Term V)

def localValue (k : κ) (s t : ℝ) (ω : V → Rotor) :=
  factor (diagram G).wires (ports k) (external s k (G k))
    (assign G originValue + t • assign G slopeValue) ((diagram G).localRead Prod.fst k) ω

theorem read_one (k : κ) (hg : (G k).double = false) (u : Finset (Port κ)) (ω : V → Rotor) :
    (diagram G).localRead Prod.fst k u ω =
      symbol (x k ∉ u) (y k ∈ u) (ω ((G k).vertex false)) := by
  rw [Incidence.localRead,slots_at G k]
  simp only [hg,Bool.false_eq_true,ite_false,Finset.prod_singleton]
  rfl

theorem read_two (k : κ) (hg : (G k).double = true) (u : Finset (Port κ)) (ω : V → Rotor) :
    (diagram G).localRead Prod.fst k u ω =
      symbol (x k ∉ u) (y k ∈ u) (ω ((G k).vertex false)) *
        symbol (X k ∉ u) (Y k ∈ u) (ω ((G k).vertex true)) := by
  rw [Incidence.localRead,slots_at G k,ite_eq_left hg,Finset.prod_pair (by simp)]
  rfl

theorem read_field {k : κ} {i : V} {b : ℝ} (he : G k = field i b)
    (s t : ℝ) (ω : V → Rotor) :
    localValue G k s t ω = 1 + (s : ℂ) * reading t ω (G k) := by
  have hd : (G k).double = false := by rw [he]; rfl
  rw [localValue,he,external,factor_longField (by simp [ports]) (by simp [ports])
    (x_wire G k) (y_wire G k)]
  simp only [read_one G k hd,he,vertex,reading]
  simp [x,y,pin,axis]
  ring

theorem read_plus {k : κ} {i : V} {p : ℝ} (he : G k = plus i p)
    (s t : ℝ) (ω : V → Rotor) :
    localValue G k s t ω = 1 + (s : ℂ) * reading t ω (G k) := by
  have hd : (G k).double = false := by rw [he]; rfl
  rw [localValue,he,external,factor_posSource (by simp [ports]) (by simp [ports]) (by simp [ports])
    (x_wire G k) (y_wire G k) (h_not_wire G k)]
  simp only [read_one G k hd,he,vertex,reading]
  simp [x,y,h,pin,assign,he,originValue,slopeValue]
  ring

theorem read_minus {k : κ} {i : V} {q : ℝ} (he : G k = minus i q)
    (s t : ℝ) (ω : V → Rotor) :
    localValue G k s t ω = 1 + (s : ℂ) * reading t ω (G k) := by
  have hd : (G k).double = false := by rw [he]; rfl
  rw [localValue,he,external,factor_negSource (by simp [ports]) (by simp [ports]) (by simp [ports])
    (x_wire G k) (y_wire G k) (h_not_wire G k)]
  simp only [read_one G k hd,he,vertex,reading]
  simp [x,y,h,pin,assign,he,originValue,slopeValue]
  ring

end Term

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end
