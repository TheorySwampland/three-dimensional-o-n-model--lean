module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Raise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Shift.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Projection.Law.Read

/-! The actual block posterior of a lifted neutral column differs from
the reduced packet transfer by a scalar constant. Centering with the
stationary law removes this difference on every finite stationary slice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Neutral

open Critical Reference Module MvPowerSeries Finset
open Reference.Action Reference.Action.Series
open Packet.Field
open Packet.Field.Low (Setup)
open Meet.Restart.Layer (average block block_unit shiftMap unitTest)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open LocalTest (regular)
open scoped Classical

private theorem term_scalar_unit {ι E : Type*} [DecidableEq ι] [AddCommGroup E] [Module ℝ E]
    (c : MvPowerSeries ι ℝ) (e : E) (d : ι →₀ ℕ) :
    term d (c • embed e) = coeff d c • e := by
  rw [term_smul,Finset.sum_eq_single_of_mem (d,0) (by simp)]
  · exact congrArg (coeff d c • ·) (Series.initial e)
  · intro b hb hne
    rw [term_embed,ite_eq_right,smul_zero]
    intro h
    exact hne (Prod.ext (by simpa [h] using mem_antidiagonal.mp hb) h)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}

local notation "PS" => MvPowerSeries (Fin r) ℝ
local notation "V" => Series (Fin r) (regular v.fixed)
local notation "e₀" => (embed (unitTest v.estimates) : V)
local notation "Read" => Center.reading s.dynamics.Q
local notation "B" => linear (block v.fixed v.homogeneous)
local notation "vol" => (C ((width m:ℝ)^3) : PS)

private def center (s : Setup v r) : Module.End PS V :=
  LinearMap.id - (Center.reading s.dynamics.Q).smulRight e₀

private theorem center_apply (x : V) : center s x = x - Read x • e₀ := rfl

private theorem center_unit : center s e₀ = 0 := by
  rw [center_apply,s.dynamics.law.normalized,one_smul,sub_self]

private def blockPosterior (s : Setup v r) : Module.End PS V :=
  (Return.Local.posterior s).comp B

private theorem posterior_unit : Return.Local.posterior s e₀ = e₀ := by
  apply Series.ext
  intro d
  rw [Return.Local.posterior,lift_embed,term_embed]
  exact (s.dynamics.posterior s.dynamics.potential s.dynamics.initial).approaches.fixed d

private theorem card_width : (box m).card = (width m)^3 := by
  rw [StatisticalMechanics.PhaseDiagram.Pressure.box_card,width]

private theorem blockPosterior_unit : blockPosterior s e₀ = vol • e₀ := by
  have hB : B e₀ = vol • e₀ := by
    rw [linear_embed,block_unit,card_width]
    apply Series.ext
    intro d
    rw [term_embed,term_C,term_embed]
    split <;> simp [← Nat.cast_smul_eq_nsmul ℝ]
  rw [blockPosterior,LinearMap.comp_apply,hB,map_smul,posterior_unit]

private theorem read_block (x : V) : Read (B x) = vol * Read x := by
  have hB : B x = ∑ u ∈ box m, linear (shiftMap v.fixed v.homogeneous u) x := by
    apply Series.ext
    intro d
    simp only [term_linear,block,LinearMap.sum_apply,map_sum]
  rw [hB,map_sum]
  simp only [Return.Local.reading_translate,sum_const,nsmul_eq_mul,card_width]
  rw [← map_natCast (C : ℝ →+* PS),Nat.cast_pow]

set_option maxRecDepth 1600 in
set_option maxHeartbeats 650000 in
private theorem center_transfer (x : Series (Fin r) ↥(v.U.Sym v.fixed)) :
    center s (linear (v.U.I v.fixed) (packetTransfer s x)) =
      center s (blockPosterior s (linear (v.U.I v.fixed) x)) := by
  let X := blockPosterior s (linear (v.U.I v.fixed) x)
  have hi (d : Fin r →₀ ℕ) : v.U.reynolds v.fixed (term d X) = term d X := by
    apply v.U.reynolds_fixed
    intro g
    have hT := s.dynamics.posterior s.dynamics.potential s.dynamics.initial
    simp only [X,blockPosterior,LinearMap.comp_apply,Return.Local.posterior,lift_term,
      term_linear,map_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [v.U.onTest_posterior v.estimates hT s.dynamics.invariant,
      v.U.onTest_block,v.U.invariant]
  have hx : linear (v.U.I v.fixed) (packetTransfer s x) =
      X - evaluate (average v.fixed) X • e₀ := by
    have hcomp : linear (E := ↥(v.U.Sym v.fixed))
        ((block v.fixed v.homogeneous).comp (v.U.I v.fixed)) x =
          B (linear (v.U.I v.fixed) x) := by
      apply Series.ext
      intro d
      rw [term_linear,LinearMap.comp_apply,term_linear,term_linear]
    have hx' : packetTransfer s x =
        linear (F := ↥(v.U.Sym v.fixed)) (v.U.C v.estimates) X := by
      rw [packetTransfer,LinearMap.comp_apply,LinearMap.comp_apply,hcomp]
      rw [show X = blockPosterior s (linear (v.U.I v.fixed) x) from rfl,
        blockPosterior,LinearMap.comp_apply,Return.Local.posterior]
    apply Series.ext
    intro d
    rw [hx',term_linear,term_linear]
    rw [v.U.project v.estimates (term d X),hi d,map_sub,term_scalar_unit,
      evaluate_coeff (average v.fixed)]
  rw [hx,map_sub,map_smul,center_unit]
  have hz : evaluate (average v.fixed) X • (0 : V) = 0 := by
    apply Series.ext
    intro d
    rw [term_smul]
    simp only [map_zero,smul_zero,sum_const_zero]
  rw [hz,sub_zero]

variable (w : Neutral s)

def centered (j : Fin r) : V :=
  let y := linear (E := ↥(v.U.Sym v.fixed)) (v.U.I v.fixed) (w.column j)
  y - Read y • e₀

private theorem centered_eq (j : Fin r) :
    w.centered j = center s (linear (v.U.I v.fixed) (w.column j)) := rfl

theorem centered_zero (j : Fin r) :
    term 0 (w.centered j) = v.U.I v.fixed (s.dynamics.basis j) := by
  let y := linear (v.U.I v.fixed) (w.column j)
  have hy : term 0 y = v.U.I v.fixed (s.dynamics.basis j) := by
    rw [term_linear,w.initial]
  have hr : coeff 0 (Read y) = 0 := by
    rw [Center.reading,value_coeff,Finsupp.antidiagonal_zero,Finset.sum_singleton,
      s.dynamics.law.initial,hy,v.U.centered]
  change term 0 (center s y) = _
  rw [center_apply,map_sub,term_scalar_unit,hr,zero_smul,sub_zero,hy]

variable
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F) (M : ℕ)

private theorem center_commutes (x : V) (L : V →ₗ[PS] PS) :
    a.eval M (L (blockPosterior s (center s x))) =
      a.eval M (L (center s (blockPosterior s x))) := by
  have h : a.eval M (Read (blockPosterior s x)) = a.eval M (vol * Read x) := by
    change a.eval M (Read (Return.Local.posterior s (B x))) = _
    rw [← packet_stationary_read s a M,read_block]
  simp only [center_apply,map_sub,map_smul,blockPosterior_unit,smul_smul,smul_eq_mul,map_mul]
  rw [h,map_mul,mul_comm (a.eval M (Read x)) (a.eval M vol)]

theorem centered_motion (j : Fin r) (L : V →ₗ[PS] PS) :
    a.eval M (L (Return.Local.posterior s (B (w.centered j)))) =
      a.eval M (L (w.centered j + ∑ i, w.increment i j • w.centered i)) := by
  change a.eval M (L (blockPosterior s (center s (linear (v.U.I v.fixed) (w.column j))))) = _
  rw [center_commutes,← center_transfer,w.motion]
  simp only [map_add,map_sum,map_smul,← centered_eq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Neutral
end
