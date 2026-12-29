module

public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! Two copies of a periodic clock become a clock of twice the period
when each visit to zero exchanges the two copies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Clock

/-- The switch is applied only on the last temporal edge. -/
def next (L : ℕ+) (twist : Bool) (x : Bool × ZMod L.val) : Bool × ZMod L.val :=
  (if x.2+1 = 0 then x.1 ^^ twist else x.1,x.2+1)

theorem next_injective (L : ℕ+) (twist : Bool) : Function.Injective (next L twist) := by
  intro x y h
  have ht : x.2 = y.2 := add_right_cancel (congrArg Prod.snd h)
  refine Prod.ext ?_ ht
  have hs := congrArg Prod.fst h
  change (if x.2+1 = 0 then x.1 ^^ twist else x.1) =
    (if y.2+1 = 0 then y.1 ^^ twist else y.1) at hs
  rw [← ht] at hs
  split_ifs at hs
  · exact Bool.xor_left_inj.mp hs
  · exact hs

private theorem double_val (L : ℕ+) : (2*L).val = L.val+L.val := by
  simp only [PNat.mul_coe,PNat.val_ofNat,two_mul]

/-- The coordinate in the concatenated pair of periods. -/
def encode (L : ℕ+) (x : Bool × ZMod L.val) : ZMod (2*L).val :=
  (x.2.val+(if x.1 then L.val else 0) : ℕ)

private theorem encode_val (L : ℕ+) (x : Bool × ZMod L.val) :
    (encode L x).val = x.2.val+(if x.1 then L.val else 0) := by
  apply ZMod.val_natCast_of_lt
  rw [double_val]
  rcases x with ⟨b,t⟩
  change t.val+(if b then L.val else 0) < L.val+L.val
  have ht := ZMod.val_lt t
  cases b <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> omega

theorem encode_injective (L : ℕ+) : Function.Injective (encode L) := by
  rintro ⟨b,x⟩ ⟨c,y⟩ h
  have hv := congrArg ZMod.val h
  rw [encode_val, encode_val] at hv
  change x.val+(if b then L.val else 0) = y.val+(if c then L.val else 0) at hv
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  cases b <;> cases c <;> simp only [Bool.false_eq_true,ite_true,ite_false] at hv
  · exact Prod.ext rfl (ZMod.val_injective _ (by omega))
  · omega
  · omega
  · exact Prod.ext rfl (ZMod.val_injective _ (Nat.add_right_cancel hv))

/-- Number the false copy before the true copy. -/
def twistedEquiv (L : ℕ+) : (Bool × ZMod L.val) ≃ ZMod (2*L).val :=
  Equiv.ofBijective (encode L) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨encode_injective L,by rw [Fintype.card_prod,Fintype.card_bool,ZMod.card,ZMod.card,
      PNat.mul_coe,PNat.val_ofNat]⟩)

private theorem next_eq_cast (L : ℕ+) (t : ZMod L.val) :
    t+1 = ((t.val+1 : ℕ) : ZMod L.val) := by
  rw [Nat.cast_add,ZMod.natCast_zmod_val,Nat.cast_one]

theorem wrap_iff (L : ℕ+) (t : ZMod L.val) : t+1 = 0 ↔ t.val+1 = L.val := by
  rw [next_eq_cast L t]
  constructor
  · intro h
    have ht := ZMod.val_lt t
    by_contra hn
    have hlt : t.val+1 < L.val := by omega
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hlt,ZMod.val_zero] at hv
    omega
  · intro h
    rw [h,ZMod.natCast_self]

/-- In this numbering a twisted step is ordinary addition by one
modulo the double period. -/
theorem twistedEquiv_next (L : ℕ+) (x : Bool × ZMod L.val) :
    twistedEquiv L (next L true x) = twistedEquiv L x+1 := by
  change encode L (next L true x) = encode L x+1
  obtain ⟨b,t⟩ := x
  by_cases h : t+1 = 0
  · have ht := (wrap_iff L t).mp h
    rw [next,ite_eq_left h,h]
    cases b
    · change (↑((0 : ZMod L.val).val+L.val) : ZMod (2*L).val) = ↑(t.val+0)+1
      rw [ZMod.val_zero,zero_add,Nat.add_zero,← Nat.cast_one (R := ZMod (2*L).val),
        ← Nat.cast_add,ht]
    · change (↑((0 : ZMod L.val).val+0) : ZMod (2*L).val) = ↑(t.val+L.val)+1
      have hv : t.val+L.val+1 = (2*L).val := by rw [double_val]; omega
      rw [ZMod.val_zero,Nat.add_zero,Nat.cast_zero,← Nat.cast_one (R := ZMod (2*L).val),
        ← Nat.cast_add,hv,ZMod.natCast_self]
  · have hlt : t.val+1 < L.val := by
      have ht := ZMod.val_lt t
      have hne : t.val+1 ≠ L.val := fun he => h ((wrap_iff L t).mpr he)
      omega
    have hv : (t+1).val = t.val+1 := by
      rw [next_eq_cast L t,ZMod.val_natCast_of_lt hlt]
    rw [next,ite_eq_right h]
    change (↑((t+1).val+(if b then L.val else 0)) : ZMod (2*L).val) = ↑(t.val+(if b then L.val else 0))+1
    rw [hv]
    simp only [Nat.cast_add,Nat.cast_one]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Clock
end
