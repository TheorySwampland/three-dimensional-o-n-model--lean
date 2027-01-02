module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Window

/-! Pass an arbitrary ready-word replacement to all graph coefficients. The ordinary test price may be chosen after the depth multiplier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph

open Filter Finset Real WordJet PowerSeries
open Network Network.Diagram
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready Suitable Margin)
open Contact (Words Initial Controlled Valid Realization fill wall form code)
open scoped Classical Topology

variable {κ α β : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ}
    {b : Book κ} {t : F.Tone}
    {L j k s : ℕ} {H K M ε δ c K' : ℝ}
    {r : Realization b t} {f g : Words t → Direction}
open Meet (PositiveScale depth window)
open Meet.Weight (Room)
open Cut.Wall (feeAt fee_ge_one)
open Contact (fraction gain_room)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {w P : ℕ → ℝ} {N : ℕ → ℕ} {R : ℕ → F.Tone → ℝ}
    {p : ℕ → ℕ → List Signal.Mark → X → Direction}
    {B D : ℕ} {V C₀ C₁ : ℝ}

def Accurate (l : Filter ℕ) (w : ℕ → ℝ) (F : Flow.Frame κ) (b : Book κ)
    (p : ℕ → ℕ → List Signal.Mark → X → Direction) (ε : ℝ) :=
    ∀ k B M : ℕ, ∃ n : ℕ, ∀ᶠ D in atTop, ∀ᶠ s in l,
      let j := depth w D s
      ∀ t, F.size t ≤ B*window w s → ∀ x : X, ‖x‖ ≤ 1 →
      ∀ g : Words t → Direction, (∀ u, Ready ε t j u → testNorm k 1 (g u) ≤ w s^n) →
      ∀ i ≤ k, |coeff i (differential b t (Contact.probe b p s j t x) g)| ≤ w s^M

omit [NormedSpace ℝ X] in
set_option maxHeartbeats 1800000 in
theorem accuracy (hw : PositiveScale l w) (hr : Room l w P N)
    (hA : 2 ≤ F.protect) (hB : F.protect^2 < F.ratio.val)
    (hm : Margin ε b.inner b.outer)
    (ho : Contact.Ordinary l F b P N p R ε C₀ K c) : Accurate l w F b p ε := by
  obtain ⟨L,H,hbound⟩ := Cut.scheme_bound b.base b.inner b.outer
  have hscheme (t : F.Tone) : (b.scheme (form t)).Bounded L H := hbound _
  obtain ⟨C₁,hC,hroom⟩ := ho.room hA hB hm L H
  have hK₂ : 1 ≤ 2*limit κ L H K := one_le_mul_of_one_le_of_one_le (by norm_num) (limit_one ..)
  obtain ⟨W,hW,hpaid⟩ := Contact.paid b.base b.inner b.outer (one_lt_two.trans_le hA) hB hK₂
  intro k B M₀
  obtain ⟨E,hE⟩ := reserve hw hW k B M₀
  refine ⟨E,?_⟩
  filter_upwards [Meet.Weight.valid hroom.one hw B,eventually_ge_atTop 1] with D hvalid hD
  obtain ⟨M,hM,hcontrol⟩ := ho.price k _ (rate_pos k D)
  have hp := hE D hD M hM _ (fee_ge_one (κ := κ) L H ho.size)
  filter_upwards [hvalid,ho.physical,hcontrol,hr.graphs B,hr.interior D,hp,hw.pos]
    with s hstart hphys hsize hP hN hh hpos j t ht x hx g hg i hi
  have hj := hstart _ ht
  have hl := (Layer.later (F.size_nonneg t) hC).trans hj
  have hz : j ∈ Icc (Meet.Weight.start C₀ (F.size t)) (N s) := mem_Icc.mpr ⟨hl,hN⟩
  obtain ⟨r,_,hr₀⟩ := hphys t (ht.trans hP)
  have hf := hsize t (ht.trans hP) j hz x hx
  exact (coefficient (hscheme t) ho.size hh.1 (pow_nonneg hpos.le E) (exp_pos _).le
    (hroom.small t j hj) (hr₀ j hz x hx) hf hg (hroom.valid t j hj) (hpaid t) hi).trans
    (hh.2 _ ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph
end
