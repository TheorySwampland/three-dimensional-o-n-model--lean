module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Average

/-! A source of finite real magnetic readings. The field realization and its
finite alphabet symmetry suffice to read a table and transport it by symmetry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin

open Critical MeasureTheory Reference
open Letter.Packet.Field
open Letter.Packet.Field.Annulus.Symmetry (action)
open Equator.Rigid (normalizedLaw)
open Meet.Reading
open Meet.Restart.Layer (Cubic)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped Classical

/-- The data used to read local tables and act on their radial vectors. -/
structure Source (Q : FieldLaw 2) (Δ : ℝ) (m : ℕ) (A : Type)
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] where
  K : Channel (width m) A
  q : Letters A
  U : Cubic Group3 K q
  sites : ∀ g, U.site g = site g.1
  W : Reader A
  a : ℝ
  system : Letter.Packet.Field.Radial.System Q Δ
  orthogonal : Interaction.OrthogonalLaw (normalizedLaw Q)
  actual : Realizes (normalizedLaw Q) Δ K q W a
  equivariant : Letter.Packet.Field.Symmetry.Almost U.letter (normalizedLaw Q) W

namespace Source

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
  {Q Q' : FieldLaw 2} {Δ Δ' : ℝ} {m n : ℕ}

def ofModel (v : Model Q Δ m A) : Source Q Δ m A :=
  ⟨v.K,v.q,v.U,v.sites,v.W,v.a,v.system,v.orthogonal,v.actual,v.equivariant⟩

variable (v : Source Q Δ m A)

theorem cylinder (f : (↥(box n) → A) → ℝ) :
    Annulus.Local (Model.ball n) (mean v.W n f) :=
  ⟨mean_ball v.actual.inside v.actual.narrow n f,⟨_,abs_mean_le v.W n f⟩⟩

def readLinear (n : ℕ) : ((↥(box n) → A) → ℝ) →ₗ[ℝ] space Q Δ :=
  let L : ((↥(box n) → A) → ℝ) →ₗ[ℝ] Letter.Packet.Field.Radial.interior Q 0 (Model.ball n) := {
    toFun f := (v.cylinder f).vector v.system
    map_add' f g := by
      apply Subtype.ext
      let p := (v.cylinder f).mem (normalizedLaw Q) 2
      let q := (v.cylinder g).mem (normalizedLaw Q) 2
      let r := (v.cylinder (f+g)).mem (normalizedLaw Q) 2
      change r.toLp _ = p.toLp _ + q.toLp _
      rw [← p.toLp_add q]
      apply MemLp.toLp_congr
      exact .of_forall fun ω => by
        simp only [mean,Pi.add_apply,add_mul,Finset.sum_add_distrib]
    map_smul' c f := by
      apply Subtype.ext
      let p := (v.cylinder f).mem (normalizedLaw Q) 2
      let r := (v.cylinder (c • f)).mem (normalizedLaw Q) 2
      change r.toLp _ = c • p.toLp _
      rw [← p.toLp_const_smul c]
      apply MemLp.toLp_congr
      exact .of_forall fun ω => by
        simp only [mean,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum] }
  (Letter.Packet.Field.Radial.inward v.system 0 (Model.ball n)).toLinearMap.comp L

theorem readLinear_apply (f : (↥(box n) → A) → ℝ) :
    v.readLinear n f = (v.cylinder f).read v.system := rfl

theorem rotated (f : (↥(box n) → A) → ℝ) (g : Group3) :
    (v.cylinder (f ∘ v.U.pattern g n)).read v.system =
      action v.system v.orthogonal g ((v.cylinder f).read v.system) := by
  rw [← Annulus.Local.read_transform]
  apply congrArg (Letter.Packet.Field.Radial.inward v.system 0 (Model.ball n))
  apply Subtype.ext
  apply Lp.ext
  refine ((v.cylinder _).represents v.system).trans (Filter.EventuallyEq.trans ?_
    (((v.cylinder f).transform g).represents v.system).symm)
  filter_upwards [v.equivariant.pattern v.U v.sites (fun _ => rfl)] with ω hω
  let e : Equiv.Perm (↥(box n) → A) :=
    ⟨v.U.pattern g n,v.U.pattern g⁻¹ n,
      fun x => by simpa only [inv_inv] using v.U.pattern_inv g⁻¹ n x,v.U.pattern_inv g n⟩
  refine Fintype.sum_equiv e _ _ fun x => congrArg (f (v.U.pattern g n x) * ·) (hω g n x).symm

theorem pattern_eq (v' : Source Q' Δ' m A) (h : v'.U.letter = v.U.letter) (g : Group3) :
    v'.U.pattern g n = v.U.pattern g n := by
  funext x i
  have hs : v'.U.index g n i = v.U.index g n i := by
    apply Subtype.ext
    change v'.U.site g i.val = v.U.site g i.val
    rw [v'.sites,v.sites]
  unfold Cubic.pattern
  rw [hs,h]

end Source
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin
end
