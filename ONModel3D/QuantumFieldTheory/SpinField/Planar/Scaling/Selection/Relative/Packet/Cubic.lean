module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Global
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Cubic

/-! Use the actual Reynolds projection for the letter action.
The remaining moment estimate concerns only centered invariant
cylinders annihilated by the low energy coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet

open Reference Meet.Reading Meet.Reading.Orbit Module
open LocalTest (regular)
open Meet.Restart.Layer (advance Cubic)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A Γ ι : Type} [Group Γ] [Fintype Γ]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    (U : Cubic Γ K q) (e : Estimates hk) (hh : Homogeneous q)

theorem retraction : Retraction ((U.I hk).comp (U.C e)) := by
  have h (x) : U.C e (U.I hk x) = x := DFunLike.congr_fun (U.retract e) x
  constructor
  · intro x
    simp only [LinearMap.comp_apply,h]
  · exact ⟨U.projection hk,fun x => (U.lift e x).symm⟩
  · intro n x hx
    rw [Localized,LinearMap.comp_apply,U.lift,U.projection_localize,hx]
  intro p hp
  exact ⟨2,by norm_num,fun x => U.lp_bound e
    (by exact_mod_cast (by omega : 1 ≤ p)) (by simp) x⟩

variable [Fintype ι] [DecidableEq ι] {α : Type} [Fintype α] {V : α → Type}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    [∀ i, FiniteDimensional ℝ (V i)] {γ : α → ℝ}

def joint (J : U.Sym hk →ₗ[ℝ] (ι → ℝ)) (L : ∀ i, U.Sym hk →ₗ[ℝ] V i) :=
  (J.prod (LinearMap.pi L)).comp (U.C e)

def high (J : U.Sym hk →ₗ[ℝ] (ι → ℝ)) (L : ∀ i, U.Sym hk →ₗ[ℝ] V i) :
    Set (regular hk) :=
  invisible ((U.I hk).comp (U.C e)) (joint U e J L)

theorem cubic_split (J : U.Sym hk →ₗ[ℝ] (ι → ℝ)) (L : ∀ i, U.Sym hk →ₗ[ℝ] V i)
    (hb : Controlled (joint U e J L)) (hs : Function.Surjective J)
    (hj : ∀ x, J (U.reduced hh e x) = J x)
    (hl : ∀ i x, L i (U.reduced hh e x) = γ i • L i x) (hn : ∀ i, γ i ≠ 1)
    (ht : SpatialTail (advance hh e)) (hd : Decays (advance hh e) (high U e J L)) :
    ∃ B G, Center.Splits (E := ↥(U.Sym hk)) (U.reduced hh e) B
      (row (E := ↥(U.Sym hk)) J) G := by
  have h (x) : U.C e (U.I hk x) = x := DFunLike.congr_fun (U.retract e) x
  have hJ : Controlled (J.comp (U.C e)) := by
    obtain ⟨k,p,hp,C,hC,ha⟩ := hb
    exact ⟨k,p,hp,C,hC,fun x => (le_max_left _ _).trans (ha x)⟩
  refine advance_split (E := ↥(U.Sym hk)) (C := U.C e) (I := U.I hk) (hk := hk)
    (ι := ι) (α := α) (W := V) (γ := γ) (J := J) (L := L)
    hh e h (retraction U e).extends_L2 (U.reduced_apply e hh)
    hJ hj hs hl hn (fun x hx hx' => ?_)
  have he (y) : joint U e J L ((U.I hk).comp (U.C e) y) = joint U e J L y := by
    simp only [joint,LinearMap.comp_apply,h]
  refine Decays.absolute (hk := hk) (P := advance hh e) (x := U.I hk x)
    (π := (U.I hk).comp (U.C e)) (J := joint U e J L) hd ht (extends_advance hh e)
    (retraction U e) hb he ?_
  constructor
  · rw [LinearMap.comp_apply,h]
  rw [joint,LinearMap.comp_apply,h]
  exact Prod.ext hx (funext hx')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet
end
