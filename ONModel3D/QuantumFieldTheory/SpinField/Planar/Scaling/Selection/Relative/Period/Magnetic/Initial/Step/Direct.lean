module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Step.Observe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Step.Mixture

/-! The uncompressed graph update evaluates the actual independent
private transition law, with every parent and child read on the
same field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Step

open MeasureTheory Network Network.Flow Critical Finset
open Slot (Room Mass Local)
open Reference (Reader)
open Letter.Packet.Sensor (D)
open Letter.Packet.Field (child)
open Initial.Window (shrink)
open Report (Active Mode site)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Network.Flow.Frame κ}
    {u q d γ σ : ℝ} {g : Layout F u q} {η : Wide} {o : F.Tables}
    {L : Table.Map (Local F u)} {Y : A → Mass F u} {T : Reader A} {μ : FieldLaw 2}
    {B m : ℕ} {ψ : RealTest} {i : Fin 2} {K : Reference.Channel (width m) A}
    (S : Report.Step F u d σ m A Θ)

def layout (s : Active m S.r) :=
  S.region.layout s.val (mem_powerset.mp s.property) (fun _ => false)

theorem layout_scale (s : Active m S.r) (j : Fin s.val.card) :
    (layout S s).scale j = Recovery.Letter.Bump.mesh m :=
  Subtype.ext (Report.tile_zero (F := F) (m := m))

def direct (η : Wide) (Y : A → Mass F u) (a : A) :=
  ∑ θ, ∑ s : Active m S.r, ∑ j, S.weights.coefficient a θ s.val j •
    (layout S s).product η S.protect S.region.small
      (fun r => raw S.mark Y (j r))

def siteValue (T : Reader A) (d : ℝ) (m B n : ℕ) (ω : Field 2) (j : Site) :=
  T.law (child d m (D d ((B^n-1)/2) ω) j)

def factor (T : Reader A) (B n : ℕ) (ψ : RealTest) (i : Fin 2)
    (s : Active m S.r) (j : Fin s.val.card → Mode A) (ω : Field 2) :=
  active (siteValue T d m B n ω) S.mark s j * ω (componentTest i ψ)

variable [Fintype κ] {h : Room F u η γ} (V : Observation h o g μ d B i ψ L)

include V in
theorem direct_read (hr : Represents g η d Y T) (n : ℕ)
    (s : Active m S.r) (j : Fin s.val.card → Mode A) :
    Integrable (factor S T B n ψ i s j) μ.toMeasure ∧
      N.eval _ (shrink h n ((layout S s).product η S.protect S.region.small
        (fun r => raw S.mark Y (j r)))) L =
          ∫ ω, factor S T B n ψ i s j ω ∂μ.toMeasure := by
  let v (r) (ω : Field 2) := child d m (D d ((B^n-1)/2) ω) (site s.val r).val
  have hv (r) : MeasurePreserving (v r) μ.toMeasure μ.toMeasure :=
    (Window.cell V.conformal V.odd V.ratio n (site s.val r)).preserves
  have hz : Moments μ (fun ω => ω (componentTest i ψ)) :=
    Stress.Shear.Net.Law.memLp_power V.regular.products _
  let A₀ := (((N.eval (Local F u)).flip L).comp (shrink h n)).compContinuousMultilinearMap
    ((layout S s).product η S.protect S.region.small)
  exact ⟨private_integrable hv hz T S.mark j,mixture A₀ hv hz
    (V.row hr n (layout S s) (site s.val) (fun _ => rfl) (layout_scale S s)) S.mark j⟩

include V in
theorem direct_step (hr : Represents g η d Y T) (n : ℕ)
    (hk : S.weights.Realizes K S.mark S.r) (a : A) :
    N.eval _ (shrink h n (direct S η Y a)) L =
      ∫ ω, ((Letter.Packet.Sensor.step d K T).law (D d ((B^n-1)/2) ω)).mass a *
        ω (componentTest i ψ) ∂μ.toMeasure := by
  let X (θ) (s : Active m S.r) (j) := fun ω =>
    S.weights.coefficient a θ s.val j * factor S T B n ψ i s j ω
  have hi (θ s j) : Integrable (X θ s j) μ.toMeasure :=
    (direct_read S V hr n s j).1.const_mul _
  simp only [direct,map_sum,map_smul,_root_.smul_apply,_root_.sum_apply,smul_eq_mul,
    fun s j => (direct_read S V hr n s j).2]
  simp_rw [← integral_const_mul]
  have hsum : (∑ θ, ∑ s, ∑ j, ∫ ω, X θ s j ω ∂μ.toMeasure) =
      ∫ ω, ∑ θ, ∑ s, ∑ j, X θ s j ω ∂μ.toMeasure := by
    rw [integral_finsetSum _ (fun θ _ => integrable_finsetSum _ fun s _ =>
      integrable_finsetSum _ fun j _ => hi θ s j)]
    refine sum_congr rfl fun θ _ => ?_
    rw [integral_finsetSum _ (fun s _ => integrable_finsetSum _ fun j _ => hi θ s j)]
    exact sum_congr rfl fun s _ => (integral_finsetSum _ (fun j _ => hi θ s j)).symm
  refine hsum.trans (integral_congr_ae (.of_forall fun ω => ?_))
  have he := congrArg (· * ω (componentTest i ψ))
    (expectation hk (siteValue T d m B n ω) a)
  simp only [sum_mul,mul_assoc] at he
  exact he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Step
end
