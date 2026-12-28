module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Witness.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Packing

/-! When a uniform one-root estimate fails, stop at the first
failure in its row. A peak before that index still has a witness,
while its full past is bounded on those same finite volumes. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Witness

open Critical Filter Packing
open Newton.Contact (Roots)

variable {D A C : ℝ} {β : Band} {i L : ℕ}

def Valid (β : Band) (A : ℝ) (L i : ℕ) : Prop :=
  ∀ᶠ N in atTop, Cost (in_band β.property) A N L i

/-- Even the witnessing radius has the larger comparison constant
on the very same graph. -/
def AtPeak (β : Band) (A C : ℝ) (L i : ℕ) : Prop :=
  Weak.Peak β i ∧ ∃ᶠ N in atTop, Nonempty (Witness β A N L i) ∧
    ∀ k ≤ i, Cost (in_band β.property) (C*A) N L k

theorem failure (h : ¬ ∃ K > (0:ℝ), Roots D K L) (hA : 0 < A) :
    ∃ (β : Band) (i : ℕ), (2:ℝ)^i * m β ≤ D ∧ ¬ Valid β A L i := by
  by_contra! hn
  refine h ⟨pointDecayConstant*A,mul_pos pointDecayConstant_pos hA,fun β hb i hw => ?_⟩
  exact (hn ⟨β,hb⟩ i hw).mono fun _ hN => hN.root hA.le

theorem choose (h : ¬ ∃ K > (0:ℝ), Roots D K L) (hL : 4 ≤ L) :
    ∃ C > (0:ℝ), ∀ᶠ A in atTop, ∃ (β : Band) (i : ℕ),
      (2:ℝ)^i * m β ≤ D ∧ AtPeak β A C L i := by
  classical
  let C := 1372 * Weak.scaleCost 4
  have hs := Weak.scaleCost_pos (show 1 ≤ 4 by decide)
  have hC : 0 < C := mul_pos (by norm_num) hs
  obtain ⟨B₀,_,h₀⟩ := fixed 0
  obtain ⟨B₁,_,h₁⟩ := fixed 1
  have ht : Tendsto (fun A => C*A) atTop atTop := tendsto_id.const_mul_atTop hC
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_gt_atTop 0,ht.eventually_ge_atTop B₀,
    ht.eventually_ge_atTop B₁] with A hA hu hv
  obtain ⟨β,j,hw,hj⟩ := failure h (mul_pos hC hA)
  have hβ := in_band β.property
  have hex : ∃ k, ¬ Valid β (C*A) L k := ⟨j,hj⟩
  let n := Nat.find hex
  have hn : ¬ Valid β (C*A) L n := Nat.find_spec hex
  have hn' : n ≤ j := Nat.find_min' hex hj
  have hmin (k : ℕ) (hk : k < n) : Valid β (C*A) L k := not_not.mp (Nat.find_min hex hk)
  have hh : 2 ≤ n := by
    by_contra! he
    apply hn
    obtain he|he : n = 0 ∨ n = 1 := by omega
    · rw [he]
      exact Eventually.of_forall fun N => (h₀ β β.property N L (by omega)).mono hu
    · rw [he]
      exact Eventually.of_forall fun N => (h₁ β β.property N L (by omega)).mono hv
  obtain ⟨i,hp,hi,hq⟩ := Weak.pick hβ (by decide : 1 ≤ 4)
    (show 4 ≤ (2:ℕ)^n from Nat.pow_le_pow_right (by decide : 0 < 2) hh)
  have hin : i+2 ≤ n := by
    refine (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ?_
    rwa [pow_add,mul_comm]
  have hf : ¬ Valid β A L i := by
    intro ht
    apply hn
    exact ht.mono fun N hN => (hN.compare hA.le hL hin hq).mono
      (le_of_eq (by unfold C; ring))
  have hist : ∀ᶠ N in atTop, ∀ k ≤ i, Cost hβ (C*A) N L k :=
    (eventually_all_finite (Set.finite_Iic i)).mpr fun k hk => hmin k
      (lt_of_le_of_lt (show k ≤ i from hk) (by omega))
  refine ⟨β,i,dyadic_mono hβ (by omega) hw,hp,?_⟩
  exact ((not_eventually.mp hf).and_eventually hist).mono fun N he =>
    ⟨exists_of_failure he.1,he.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Witness
