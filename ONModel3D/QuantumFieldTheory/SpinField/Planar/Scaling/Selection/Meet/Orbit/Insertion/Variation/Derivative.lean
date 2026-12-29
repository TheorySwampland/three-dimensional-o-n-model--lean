module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Absolute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Quotient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Pulse

/-! The directional derivative is read from a monomial with degree
larger than the requested output order. Its coefficient contains a
single copy of the direction and no higher powers of that direction.
The finite identity applies to any set of disclosed letters. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation

open Reference Reference.LocalTest MeasureTheory Filter Finset
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {r : ℕ} {K : Channel (width r) A} {hk : K.push q = q}
    {e : Estimates hk} {n j k N : ℕ}

open Recovery.Layer.Band.Tree (combine)
open Restart.Layer (potential potential_zero)

variable {ι : Type*} {h : Row ι hk}

open Restart.Layer (potentialMap shiftMap)
variable [DecidableEq ι] {a d : ι →₀ ℕ} {u : Row ι hk} {v : regular hk}
    {T U : (ι →₀ ℕ) → Module.End ℝ (regular hk)}

theorem finite_change (e : Estimates hk) (h₀ : h 0 = 0) (u₀ : u 0 = 0)
    (hu : ∀ b, u b = h b + if b = a then v else 0)
    (hd : d.degree < a.degree) (n : ℕ) (S : Finset Site) (f : regular hk) :
    read (finiteWeights e u u₀ n) S f (d+a) - read (finiteWeights e h h₀ n) S f (d+a) =
      covariance (evaluation (finiteWeights e h h₀ n) S) f (potential hk n v) d := by
  have ha : a ≠ 0 := fun h => by rw [h,map_zero] at hd; exact (Nat.not_lt_zero _ hd)
  have hm (b) : potential hk n (u b) =
      potential hk n (h b) + if b = a then potential hk n v else 0 := by
    rw [hu]
    split
    · exact map_add (potentialMap hk n) _ _
    rw [add_zero,add_zero]
  have hz : ∀ b : ι →₀ ℕ, b.degree ≤ (d+a).degree →
      (finiteWeights e u u₀ n).entry b =
        (tilt (finiteWeights e h h₀ n) ha (potential hk n v)).entry b := by
    intro b hb
    rw [map_add] at hb
    exact pulse e (h := fun c => potential hk n (h c)) (k := fun c => potential hk n (u c))
      (by rw [h₀,potential_zero]) (by rw [u₀,potential_zero]) ha hm b (by omega)
  have he := LinearMap.congr_fun (Density.posterior_prefix hz S (d+a) le_rfl) f
  unfold read
  rw [he]
  exact tilt_change (finiteWeights e h h₀ n) ha (potential hk n v) S f hd

theorem change_limit {J : ℕ → Finset Site} {h₀ : h 0 = 0} {u₀ : u 0 = 0}
    (hT : Approaches (finiteWeights e h h₀) J T) (hU : Approaches (finiteWeights e u u₀) J U)
    (hu : ∀ b, u b = h b + if b = a then v else 0)
    (hd : d.degree < a.degree) (f : regular hk) {G : regular hk}
    (hc : Close (fun n => covariance (evaluation (finiteWeights e h h₀ n) (J n))
      f (potential hk n v) d) (fun _ => G)) :
    U (d+a) f - T (d+a) f = G := by
  apply Subtype.ext
  have hg := hc.tends.add (tendsto_const_nhds (x := G.val))
  simp only [sub_add_cancel,zero_add] at hg
  refine tendsto_nhds_unique (((hU (d+a) f).sub (hT (d+a) f)).congr' ?_) hg
  exact .of_forall fun n => congrArg Subtype.val (finite_change e h₀ u₀ hu hd n (J n) f)

theorem derivative (he : Screen e) (hh : Homogeneous q) {h₀ : h 0 = 0} {u₀ : u 0 = 0}
    (hT : Approaches (finiteWeights e h h₀) cubes.box T)
    (hU : Approaches (finiteWeights e u u₀) cubes.box U)
    (hu : ∀ b, u b = h b + if b = a then v else 0)
    (hd : d.degree < a.degree) (f : regular hk) :
    (∀ m p, 2 ≤ p → Summable fun x =>
      Moment.size hk m p (covariance T f (shiftMap hk hh x v) d).val) ∧
    HasSum (fun x => (covariance T f (shiftMap hk hh x v) d).val)
      (U (d+a) f - T (d+a) f).val := by
  obtain ⟨hs,G,hG,hc⟩ := absolute he hh hT f v d
  exact ⟨hs,(change_limit hT hU hu hd f hc).symm ▸ hG⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation
