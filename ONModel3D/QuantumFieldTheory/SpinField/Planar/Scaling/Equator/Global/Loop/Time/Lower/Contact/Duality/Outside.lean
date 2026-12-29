module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Switch.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Assemble.Definition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Region

/-! A marked angular reading acts on only one side of an assembled layer. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality.Side

open Matrix UniqueCFT.Entropy
open Light.Slab Angular
open Recovery.Plane.Balance.Heat.Board (Double)
open Recovery.Plane.Pressure.Thermal
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Row)
open scoped Classical Kronecker Matrix.Norms.L2Operator

private theorem norm_identity_left {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (a : I) (N : Matrix J J ℂ) : ‖(1 : Matrix I I ℂ) ⊗ₖ N‖ = ‖N‖ := by
  let f := reindexStarAlgEquiv ℂ ℂ (Equiv.prodComm J I)
  have hf : f (N ⊗ₖ (1 : Matrix I I ℂ)) = (1 : Matrix I I ℂ) ⊗ₖ N := by
    ext ⟨i,j⟩ ⟨i',j'⟩
    change N j j' * (1 : Matrix I I ℂ) i i' = (1 : Matrix I I ℂ) i i' * N j j'
    exact mul_comm _ _
  rw [← hf, StarAlgEquiv.norm_map]
  exact NonUnitalStarAlgHom.norm_map (Light.Edge.tensorRight J I)
    (Light.Edge.tensorRight_injective J I a) N

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq Z]
    {d : Double X} {e : Double Y} {n : ℕ} {s : Finset Bit}

theorem outside_factor (E : d.Site ⊕ e.Site ≃ Z) (q : Sweep.Site → Z)
    (hfit : ∀ j ∈ s, j.2 < n) (hq : Set.InjOn q (↑(s.image Prod.fst)))
    (hy : ∀ z ∈ s.image Prod.fst, ∀ x : d.Site, q z ≠ E (.inl x)) (M : Matrix (Row s) (Row s) ℂ) :
    ∃ N : Matrix (e.SpinTable n) (e.SpinTable n) ℂ, ‖N‖ ≤ ‖M‖ ∧
      (matrixPeriod q hfit M).submatrix (Joint.state n E) (Joint.state n E) =
        (1 : Matrix (d.SpinTable n) (d.SpinTable n) ℂ) ⊗ₖ N := by
  let a₀ : d.SpinTable n := fun _ _ => false
  let N : Matrix (e.SpinTable n) (e.SpinTable n) ℂ := Matrix.of fun b b' =>
    matrixPeriod q hfit M (Joint.state n E (a₀,b)) (Joint.state n E (a₀,b'))
  have hadd (j : s) : ∃ y : e.Site, q j.val.1 = E (.inr y) := by
    obtain ⟨v, hv⟩ := E.surjective (q j.val.1)
    cases v with
    | inl x => exact False.elim (hy _ (Finset.mem_image_of_mem Prod.fst j.prop) x hv.symm)
    | inr y => exact ⟨y, hv.symm⟩
  have hread (a a' : d.SpinTable n) (b : e.SpinTable n) :
      periodRead q hfit (Joint.state n E (a,b)) = periodRead q hfit (Joint.state n E (a',b)) := by
    funext j
    obtain ⟨v, hv⟩ := hadd j
    change Joint.state n E (a,b) (q j.val.1) ⟨j.val.2, hfit _ j.prop⟩ =
      Joint.state n E (a',b) (q j.val.1) ⟨j.val.2, hfit _ j.prop⟩
    rw [hv, Joint.state_right, Joint.state_right]
  have hleft (x : d.Site) (k : Fin n) : (E (.inl x),k) ∉ periodSupport q hfit := by
    intro h
    obtain ⟨j, hj, _⟩ := (mem_periodSupport_iff q hfit _).mp h
    exact hy _ (Finset.mem_image_of_mem Prod.fst j.prop) x hj
  have hrest_move {a a' : d.SpinTable n} {b b' : e.SpinTable n}
      (h : periodRest q hfit (Joint.state n E (a,b)) = periodRest q hfit (Joint.state n E (a,b'))) :
      periodRest q hfit (Joint.state n E (a',b)) = periodRest q hfit (Joint.state n E (a',b')) := by
    funext p
    obtain ⟨z, hz⟩ := E.surjective p.val.1
    change Joint.state n E (a',b) p.val.1 p.val.2 = Joint.state n E (a',b') p.val.1 p.val.2
    have hp := congrFun h p
    change Joint.state n E (a,b) p.val.1 p.val.2 = Joint.state n E (a,b') p.val.1 p.val.2 at hp
    cases z with
    | inl x => simp only [← hz, Joint.state_left]
    | inr y =>
      simp only [← hz, Joint.state_right] at hp ⊢
      exact hp
  have hrest (a a' : d.SpinTable n) (b b' : e.SpinTable n) :
      periodRest q hfit (Joint.state n E (a,b)) = periodRest q hfit (Joint.state n E (a',b')) ↔
        a = a' ∧ periodRest q hfit (Joint.state n E (a₀,b)) = periodRest q hfit (Joint.state n E (a₀,b')) := by
    constructor
    · intro h
      have ha : a = a' := by
        funext x k
        have hx := congrFun h ⟨(E (.inl x),k), hleft x k⟩
        change Joint.state n E (a,b) (E (.inl x)) k = Joint.state n E (a',b') (E (.inl x)) k at hx
        simpa only [Joint.state_left] using hx
      subst a'
      exact ⟨rfl, hrest_move h⟩
    · rintro ⟨rfl, h⟩
      exact hrest_move h
  have he : (matrixPeriod q hfit M).submatrix (Joint.state n E) (Joint.state n E) =
      (1 : Matrix (d.SpinTable n) (d.SpinTable n) ℂ) ⊗ₖ N := by
    ext ⟨a,b⟩ ⟨a',b'⟩
    rw [Matrix.submatrix_apply, matrixPeriod_apply q hfit hq]
    simp only [hrest a a' b b', hread a a₀ b, hread a' a₀ b', Matrix.kronecker_apply]
    change _ = (1 : Matrix (d.SpinTable n) (d.SpinTable n) ℂ) a a' *
      matrixPeriod q hfit M (Joint.state n E (a₀,b)) (Joint.state n E (a₀,b'))
    rw [matrixPeriod_apply q hfit hq]
    by_cases ha : a = a' <;> simp [Matrix.one_apply, ha]
  have hn :
      ‖(matrixPeriod q hfit M).submatrix (Joint.state n E) (Joint.state n E)‖ = ‖matrixPeriod q hfit M‖ :=
    StarAlgEquiv.norm_map (reindexStarAlgEquiv ℂ ℂ (Joint.state n E).symm) (matrixPeriod q hfit M)
  rw [he, norm_identity_left a₀ N] at hn
  exact ⟨N, hn.le.trans (norm_matrixPeriod_le q hfit hq M), he⟩

theorem inside_factor (E : d.Site ⊕ e.Site ≃ Z) (q : Sweep.Site → Z)
    (hfit : ∀ j ∈ s, j.2 < n) (hq : Set.InjOn q (↑(s.image Prod.fst)))
    (hy : ∀ z ∈ s.image Prod.fst, ∀ y : e.Site, q z ≠ E (.inr y)) (M : Matrix (Row s) (Row s) ℂ) :
    ∃ N : Matrix (d.SpinTable n) (d.SpinTable n) ℂ, ‖N‖ ≤ ‖M‖ ∧
      (matrixPeriod q hfit M).submatrix (Joint.state n E) (Joint.state n E) =
        N ⊗ₖ (1 : Matrix (e.SpinTable n) (e.SpinTable n) ℂ) := by
  let E' : e.Site ⊕ d.Site ≃ Z := (Equiv.sumComm e.Site d.Site).trans E
  obtain ⟨N, hN, he⟩ := outside_factor E' q hfit hq hy M
  have hs (a : d.SpinTable n) (b : e.SpinTable n) : Joint.state n E' (b,a) = Joint.state n E (a,b) := by
    funext z
    obtain ⟨w,rfl⟩ := E.surjective z
    cases w with
    | inl x => exact (Joint.state_right n E' (b,a) x).trans (Joint.state_left n E (a,b) x).symm
    | inr y => exact (Joint.state_left n E' (b,a) y).trans (Joint.state_right n E (a,b) y).symm
  refine ⟨N, hN, ?_⟩
  ext ⟨a,b⟩ ⟨a',b'⟩
  have he' := congrFun (congrFun he (b,a)) (b',a')
  simp only [Matrix.submatrix_apply, hs, Matrix.kronecker_apply] at he' ⊢
  rw [he', mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality.Side
end
