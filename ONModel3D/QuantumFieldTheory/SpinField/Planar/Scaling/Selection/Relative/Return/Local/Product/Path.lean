module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Price.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Path.Telescope

/-! The joint stationary reading of labels at arbitrary separated
sites decays at their total energy, with only a polynomial in the
depth. The common shift is eliminated by exact translation symmetry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

open Band.Path (amount pathRate placed common_placement walk)
open Band (Spectrum)
open Digit.Hole (ShiftedTail)

variable {q : ℕ} {T : ℝ} {γ : Fin q → ℝ}

theorem separated (V : Spectrum s T) (hs : ShiftedTail v)
    (hγ : ∀ i, γ i ≤ T) (L : Dual ℝ B) (K : ℝ) :
    ∃ N l j : ℕ, 2 ≤ j ∧ ∃ H ≥ (0:ℝ),
      ∀ (n : ℕ) (x : Fin q → Site) (f : Fin q → Test),
        (∀ i, ‖x i‖ ≤ K*b^n) → (∀ i h, i ≠ h → b^n ≤ ‖x i-x h‖) →
        (∀ i, V.Above a M (γ i) (f i)) →
          |L (joint a M f x)| ≤ H*pathRate m (∑ i, γ i) N n * (∏ i, amount v M l j (f i)) := by
  let W := ∑ i, γ i
  obtain ⟨k,p,hp,C,hC,h⟩ := joint_bound a M L q (K+2) W
  obtain ⟨N,l,j,hj,H,hH,ht⟩ := path_total V a M hs hγ (le_refl W) k hp hC
  have hm : 1 ≤ m := by
    have hb : 2 < width m := by exact_mod_cast v.wide
    unfold width at hb
    omega
  refine ⟨N,l,j,hj,H,hH,?_⟩
  intro n x f hx hd hf
  obtain ⟨c,_,hr,hpos,hgap⟩ := common_placement hm hx hd
  let Z (t : ℕ) := stage a M (indices q) f x c t
  have hy (t : ℕ) (ht : t ≤ n) : Placed m (K+2) (n-t) (placed m c t x) :=
    ⟨hpos t ht,fun h => hgap t (by omega)⟩
  have hz : Z 0 = joint a M f x := stage_zero _ _ _ _ _ _
  rw [← hz]
  refine ht (fun t => L (Z t)) n (fun i => x i+c) f hr hf ?_ ?_
  · intro t htn
    let g (i : Fin q) := pathInput a M (x i+c) t (f i)
    rw [abs_sub_comm,← map_sub]
    change |L (stage a M (indices q) f x c t - stage a M (indices q) f x c (t+1))| ≤ _
    rw [stage_step]
    exact (h _ _ (hy (t+1) htn) g).1
  · let g (i : Fin q) := representative a M (walk s (x i+c) n (f i))
    change |L (stage a M (indices q) f x c n)| ≤ _
    rw [stage_eq]
    exact (h _ _ (hy n le_rfl) g).2 (Nat.sub_self n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product
end
