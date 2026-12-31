module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Step.Direct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Orbit.Reader
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit.Read
import Mathlib.Tactic.Ring

/-! Read the two colors of the actual probability table against one
exterior probe. The limits for the two colors agree, so the signed
average has precisely the same limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Reading

open Network Network.Flow Finset Critical MeasureTheory Filter
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Signed Group3 bits)
open Slot (Room Mass Local)
open Initial.Window (shrink)
open Letter.Packet.Sensor (D)
open Letter.Packet.Field (marker)
open Letter.Packet.Field.Radial (System)
open Reference (Reader)
open Equator.Rigid (normalizedLaw normalizedKernel)
open Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg (Cell Detector coefficient)
open Stress.Fusion.Odd (Full)
open UniqueCFT.Report (Law)
open scoped Classical Topology

variable {κ A : Type} [Fintype A] {F : Network.Flow.Frame κ} {u Δ γ : ℝ}
    {η : Wide} {Q : FieldLaw 2} {B : ℕ} {ρ : Group3 →* Equiv.Perm A}
    {h : Room F u η γ} {X : A × Tag.Bits → Mass F u} {T : Reader (A × Tag.Bits)}
    {L : Fin 2 → Table.Map (Local F u)} {ψ : RealTest}
local notation "G" => Signed (Fin 2)

def Seen (h : Room F u η γ) (L : Fin 2 → Table.Map (Local F u)) (Q : FieldLaw 2)
    (Δ : ℝ) (B : ℕ) (ψ : RealTest) (X : A → Mass F u) (T : Reader A) : Prop :=
  ∀ i n a, N.eval _ (shrink h n (X a)) (L i) =
    ∫ ω, (T.law (D Δ ((B^n-1)/2) ω)).mass a * ω (componentTest i ψ)
      ∂(normalizedLaw Q).toMeasure

theorem Seen.colors (ht : Seen h L Q Δ B ψ X T) (s : System Q Δ)
    (i : Fin 2) (n : ℕ) :
    N.eval _ (shrink h n (Report.colors Tag.mark X i)) (L i) =
      ∫ ω, marker T i (D Δ ((B^n-1)/2) ω) * ω (componentTest i ψ)
        ∂(normalizedLaw Q).toMeasure := by
  let v := D Δ ((B^n-1)/2)
  have hi (a) : Integrable (fun ω => Tag.mark i a *
      ((T.law (v ω)).mass a * ω (componentTest i ψ))) (normalizedLaw Q).toMeasure := by
    have hb := (reader_square _ T a).comp_measurePreserving
      (Letter.Packet.Sensor.preserving s.normalized ((B^n-1)/2))
    have hc := Stress.Shear.Net.Law.memLp_power s.regular.products
      (componentTest (N := 2) i ψ) 1
    simp only [pow_one] at hc
    exact (hb.integrable_mul hc).const_mul _
  simp only [Report.colors_apply,map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,
    smul_eq_mul,ht i n]
  simp_rw [← integral_const_mul]
  refine (integral_finsetSum univ (fun a _ => hi a)).symm.trans ?_
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only [marker,Law.mean,sum_mul,v]
  exact sum_congr rfl fun _ _ => by ring

def Leading (h : Room F u η γ) (L : Fin 2 → Table.Map (Local F u)) (Δ : ℝ)
    (Y : Fin 2 → Mass F u) (a : ℝ) : Prop :=
  ∀ i, Tendsto (fun n : ℕ => (F.ratio.val^n)^Δ * N.eval _ (shrink h n (Y i)) (L i))
    atTop (𝓝 a)

theorem Seen.leading (s : System Q Δ) (ho : Interaction.OrthogonalLaw (normalizedLaw Q))
    (hf : Full (normalizedKernel Q) Δ) (hd : 0 ≤ Δ)
    (hB : 1 < B) (hodd : _root_.Odd B) (he : F.ratio.val = B)
    {d : ℝ} {a : Detector d} (ht : Seen h L Q Δ B (a.probe Δ) X T)
    (hc : Cell (bits ρ) T) :
    Leading h L Δ (Report.colors Tag.mark X) (Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.coefficient s T) := by
  intro i
  refine (hc.remote s ho hf hd hB hodd i a).congr fun n => ?_
  rw [ht.colors s i n,he]

def Transfers (h : Room F u η γ) (L : Fin 2 → Table.Map (Local F u)) : Prop :=
  ∀ (s : G) i n (M : Mass F u),
    N.eval _ (shrink h n (Mark.Orbit.push s⁻¹ M)) (L i) =
      s.sign i * N.eval _ (shrink h n M) (L (s.perm i))

theorem Leading.project {Y : Fin 2 → Mass F u} {a : ℝ}
    (hy : Leading h L Δ Y a) (ht : Transfers h L) :
    Leading h L Δ (Mark.Orbit.project Y) a := by
  intro i
  have hc : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have he := (tendsto_finsetSum univ fun s : G => fun _ => hy (s.perm i)).const_mul
    (Fintype.card G : ℝ)⁻¹
  rw [sum_const,card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ hc.ne'] at he
  refine he.congr fun n => ?_
  simp only [Mark.Orbit.project_at,map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,
    smul_eq_mul,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [ht s i n,← mul_assoc (s.sign i),← sq,Signed.sign_sq,one_mul,mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Reading
end
