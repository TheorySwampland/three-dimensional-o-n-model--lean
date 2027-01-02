module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Expression
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Allowance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Residue.Localized
import Mathlib.Tactic.Positivity

/-! For all retained physical graphs at the selected depth, one actual finite spatial sum differentiates the unweighted reading to arbitrary exponential precision. -/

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
open Critical Reference
open Meet (window depth PositiveScale)
open Meet.Weight (Room)
open Density.Transfer (extent)
variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {x y : X}
    {l : Filter ℕ} {w P : ℕ → ℝ} {N : ℕ → ℕ} {R : ℕ → F.Tone → ℝ}
    {U : ℤ → Expansion ℕ A X}
    {V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction}
    {T : ℕ → List Signal.Mark → Profile.Panel A}
    {b₀ D n : ℕ} {C₀ C₁ : ℝ}
local notation "p₀" => Profile.sample T U
local notation "p₁" => Contact.probe b p₀
local notation "G" => Short.read b.unit b.base b.left b.right p₀
open Cut.Wall (feeAt fee_ge_one)

set_option maxHeartbeats 2400000 in
theorem deposited (hw : PositiveScale l w) (hr : Room l w P N)
    (hA : 2 ≤ F.protect) (hB : F.protect^2 < F.ratio.val)
    (hm : Margin ε b.inner b.outer)
    (ho : Contact.Ordinary l F b P N p₀ R ε C₀ K c)
    (h : Residue.Localized l w U V T F b ε b₀) : Deposited l w U V T F b b₀ := by
  obtain ⟨L,H,hbound⟩ := Cut.scheme_bound b.base b.inner b.outer
  have hscheme (t : F.Tone) : (b.scheme (form t)).Bounded L H := hbound _
  obtain ⟨C₁,hC,hroom⟩ := ho.room hA hB hm L H
  have hK₂ : 1 ≤ 2*limit κ L H K := one_le_mul_of_one_le_of_one_le (by norm_num) (limit_one ..)
  obtain ⟨W,hW,hpaid⟩ := Contact.paid b.base b.inner b.outer (one_lt_two.trans_le hA) hB hK₂
  intro k B M₀
  obtain ⟨M,hM,hcontrol⟩ := ho.price k 1 zero_lt_one
  have ha := one_le_mul_of_one_le_of_one_le hM (fee_ge_one (κ := κ) L H ho.size)
  obtain ⟨E,hE⟩ := allowance ha hW k B M₀
  obtain ⟨L₀,hL₀⟩ := h k B E
  refine ⟨L₀,?_⟩
  filter_upwards [hL₀,Meet.Weight.valid hroom.one hw B,eventually_ge_atTop 1]
    with D hloc hvalid hD
  filter_upwards [hloc,hvalid,ho.physical,hcontrol,hr.graphs B,hr.interior D,hw.large]
    with s hs hstart hphys hsize hP hN hw'
  obtain ⟨n,hn,hn',herr⟩ := hs
  refine ⟨n,hn,hn',?_⟩
  intro t ht x y hx hy i hi
  let j := depth w D s
  have hj := hstart _ ht
  have hl := (Layer.later (F.size_nonneg t) hC).trans hj
  have hz : j ∈ Icc (Meet.Weight.start C₀ (F.size t)) (N s) := mem_Icc.mpr ⟨hl,hN⟩
  obtain ⟨r,_,hr₀⟩ := hphys t (ht.trans hP)
  have h₀ := hr₀ j hz 0 (by simp)
  have h₁ := hr₀ j hz x hx
  have hf := hsize t (ht.trans hP) j hz x hx
  have hfee := hroom.small t j hj
  have hv := hroom.valid t j hj
  rw [difference (hscheme t) ho.size (exp_pos _).le hfee h₀ hv i]
  have hu : 1 ≤ M*exp (1*(j:ℝ)) := one_le_mul_of_one_le_of_one_le hM
    (one_le_exp_iff.mpr (by positivity))
  have hp := coefficient (g := residual U V T b s j t x y n) (hscheme t) ho.size hu
    (exp_pos (-(E:ℝ)*j)).le (exp_pos _).le hfee h₁ hf
    (fun u hu => herr t ht u hu x y hx hy) hv (hpaid t) hi
  rw [one_mul,mul_right_comm M] at hp
  exact hp.trans (hE w D hD s hw' _ ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph
end
