module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Rise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Push
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite flight of stairs from a fine letter to the final letter. The
corner combinations of the final letter exceed the averages of those of
the first letter by a slim vector, up to a constant and unit shift
differences of slim vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier

open Finset Filter MeasureTheory StatisticalMechanics NonGaussian Reference
open Recovery.Letter (Sensor)
open Meet.Reading (Hilbert)
open UniqueCFT.Report (Law)
open scoped Classical Topology
local notation "Ω" => SpinConfiguration 2

/-- Stairs which end at the letter of O. The kernel draws the final letter from the first one. -/
inductive Flight {B : Type} [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B] {L : ℕ}
    (ν : ProbabilityMeasure Ω) (p : Letters B) (O : Sensor B 0 L) (κ δ : ℝ) :
    ℕ → ∀ {F : Type} [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F],
      Sensor F 0 L → (F → B → ℝ) → Prop
  | last : Flight ν p O κ δ 0 O fun a b => if a = b then 1 else 0
  | next {n : ℕ} {F C : Type} [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
      [Fintype C] [Nonempty C] [MeasurableSpace C] [MeasurableSingletonClass C] {P : Sensor F 0 L}
      {K : F → Law C} {T : C → B → ℝ} (s : Stair ν p P K O (fun a b => T a.2 b) κ δ)
      (f : Flight ν p O κ δ n (coarse P K) T) : Flight ν p O κ δ (n+1) P (through K T)

/-- The corner combination of the first cell. -/
def corner {A : Type} [Fintype A] {L : ℕ} (P : Sensor A 0 L) (R : ℕ) (x : Site → A) (σ : Ω) : ℝ :=
  cut P x 0 (fun _ => (R:ℤ)) σ

variable {B : Type} [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B] {L : ℕ}
    {ν : ProbabilityMeasure Ω} {p : Letters B} {O : Sensor B 0 L} {κ δ : ℝ}

theorem corner_local {A : Type} [Fintype A] [Nonempty A] {P : Sensor A 0 L} (hκ : 0 < κ) (hκ' : κ ≤ 1)
    (hP : Floor P κ) (R : ℕ) : Centered L (R+1) (corner P R) :=
  centered_cut hκ hP hκ' fun j => ⟨by simp,le_rfl⟩

theorem Flight.under {n : ℕ} {F : Type} [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {P : Sensor F 0 L} {T : F → B → ℝ} (f : Flight ν p O κ δ n P T) : Under P O T := by
  induction f with
  | last => exact ⟨fun a b => by split_ifs <;> norm_num,fun a => by simp,fun σ i b => by simp⟩
  | next s f ih => exact under_fine s.under ih.nonneg

theorem Flight.floor {n : ℕ} {F : Type} [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {P : Sensor F 0 L} {T : F → B → ℝ} (h : Reported ν p O κ δ) (f : Flight ν p O κ δ n P T) : Floor P κ := by
  cases f with
  | last => exact h.floor
  | next s f => exact s.fine

theorem flight {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ₀ > (0:ℝ), ∀ κ : ℝ, 0 < κ → κ ≤ 1 → ∀ k : ℕ, 0 < k → ∃ d > (0:ℝ), ∃ D > (0:ℝ),
      ∀ {B : Type} [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B] {L : ℕ}
        {p : Letters B} {O : Sensor B 0 L} {δ : ℝ} (h : Reported ν p O κ δ) (hh : Homogeneous p), δ ≤ δ₀ →
      ∀ {n : ℕ} {F : Type} [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
        {P : Sensor F 0 L} {T : F → B → ℝ}, Flight ν p O κ δ n P T → ∃ Z V : Hilbert p,
        Slim h.entries_pos (2*k) d (n*D) Z ∧ Glides hh h.entries_pos (2*k) d (n*D) V ∧
        Tendsto (fun R => h.vector (corner O R) - h.vector (drop P O T (R+1+R) (corner P R))) atTop
          (𝓝 (Z+V)) := by
  obtain ⟨δ₀,hδ₀,h₁⟩ := rise hν
  refine ⟨δ₀,hδ₀,fun κ hκ hκ' k hk => ?_⟩
  obtain ⟨d,hd,D,hD,h₁⟩ := h₁ κ hκ hκ' k hk
  refine ⟨d,hd,D,hD,?_⟩
  intro B _ _ _ _ L p O δ h hh hδ n F _ _ _ _ P T f
  have hk' : 1 ≤ 2*k := by omega
  induction f with
  | last =>
    refine ⟨0,0,Slim.zero.mono le_rfl (by simp),⟨0,0,fun j => Slim.zero.mono le_rfl (by simp),by simp⟩,?_⟩
    rw [add_zero]
    refine tendsto_const_nhds.congr fun R => ?_
    rw [drop_self ((corner_local hκ hκ' h.floor R).toLocal.mono (Nat.le_add_right _ _)),sub_self]
  | @next n F C _ _ _ _ _ _ _ _ P K T s f ih =>
    obtain ⟨Z,V,hZ,hV,ht⟩ := ih
    obtain ⟨Z',V',hZ',_,hV',ht'⟩ := h₁ s hh hδ
    have hn : (n:ℝ)*D + D = ((n+1 : ℕ):ℝ)*D := by push_cast; ring
    refine ⟨Z+Z',V+V',hn ▸ hZ.add hk' hZ',hn ▸ hV.add hk' hV',?_⟩
    rw [add_add_add_comm]
    refine (ht.add ht').congr fun R => ?_
    have h₂ := (corner_local hκ hκ' s.rough R).toLocal.mono (Nat.le_add_right (R+1) R)
    have h₃ := (corner_local hκ hκ' s.fine R).toLocal.mono (Nat.le_add_right (R+1) R)
    have h₄ := f.under
    have h₅ := under_fine s.under h₄.nonneg
    have he : drop (duo P K) O (fun a b => T a.2 b) (R+1+R) (gap P (coarse P K) R) =
        fun w σ => drop (coarse P K) O T (R+1+R) (corner (coarse P K) R) w σ -
          drop P O (through K T) (R+1+R) (corner P R) w σ := by
      rw [← drop_rough (P := P) (K := K) h₂,← drop_fine (P := P) (K := K) (T := T) h₃,← drop_sub]
      rfl
    rw [he,h.vector_sub (drop_local h₄ h₂) (drop_local h₅ h₃)]
    abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier
end
