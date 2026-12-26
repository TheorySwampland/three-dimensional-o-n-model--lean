module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Terms
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Screen

/-! One vertical insertion joins opposite replicas. Its two occurrences
at the same site therefore require no extra pair separation. Only one
negative leg can pay the probe unit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe

open Collision.Ring (Zone ScreenAt Screen Front)
open Collision.Projection (unit probeSites)
open Replica.Free (Legs)

variable {I : Type} {r : I → ℝ} {D : I → Zone} {b : Site → ℝ}
    {W : Peak.Windows} {n k : ℕ} {P N U V : Legs} {Δ R c L : ℝ} {Γ : Ring.Gauge}

theorem One.front_at (ho : One W n U V)
    (hs : ScreenAt n r D b P N (probeSites W n : Set Site) L Γ) :
    Front n r D b (U ++ P) (V ++ N) := by
  cases ho with
  | empty => exact hs.toFront
  | site i hi t =>
    refine ⟨List.forall_mem_cons.mpr ⟨hs.out i hi, hs.left⟩,
      List.forall_mem_cons.mpr ⟨hs.back i hi, hs.right⟩, ?_⟩
    intro x hx y hy htag
    rcases List.mem_cons.mp hx with rfl | hx <;> rcases List.mem_cons.mp hy with rfl | hy
    · cases t <;> contradiction
    · exact hs.target y hy i hi
    · exact hs.source x hx i hi
    · exact hs.plain x hx y hy htag

theorem One.lengths (ho : One W n U V) (he : Ends W R c n k P N) :
    (U ++ P).length ≤ 2*(k+2)+1 ∧ (V ++ N).length ≤ 2*(k+2)+1 := by
  rw [List.length_append, List.length_append, he.lengths.1, he.lengths.2]
  cases ho <;> simp [Nat.add_comm]

theorem One.mass_le_at (ho : One W n U V) (he : Ends W R c n k P N) (hr : 0 < R)
    (hs : ScreenAt n r D (toll W R n) P N (probeSites W n : Set Site) L Γ) :
    Ring.massAt Γ (toll W R n) (U ++ P) (V ++ N) ≤
      32 ^ (2*(k+2)+1 + (2*(k+2)+1)) * L * charged Γ R k := by
  have hn : N.map (fun l => Γ.rate (toll W R n l.2)) = N.map (fun _ => Γ.rate R) :=
    List.map_congr_left fun l hl => congrArg Γ.rate (he.toll_far l hl)
  have hv : (V.map (fun l => Γ.rate (toll W R n l.2))).prod ≤ L := by
    cases ho with
    | empty => exact hs.one
    | site i hi t => simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one] using hs.bound i hi
  obtain ⟨h₁,h₂⟩ := ho.lengths he
  rw [Ring.massAt, List.map_append, List.prod_append, hn, List.map_const',
    List.prod_replicate, he.lengths.2, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (charged_pos Γ hr k).le
  exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add h₁ h₂))
      (zero_le_one.trans hs.one))

theorem One.front (ho : One W n U V)
    (hs : Screen n r D b P N (probeSites W n : Set Site) L Δ) :
    Front n r D b (U ++ P) (V ++ N) :=
  ho.front_at hs.general

theorem One.mass_le (ho : One W n U V) (he : Ends W R c n k P N) (hr : 0 < R)
    (hs : Screen n r D (toll W R n) P N (probeSites W n : Set Site) L Δ) :
    Ring.mass Δ (toll W R n) (U ++ P) (V ++ N) ≤
      32 ^ (2*(k+2)+1 + (2*(k+2)+1)) * L * unit Δ R k :=
  ho.mass_le_at he hr hs.general

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe
