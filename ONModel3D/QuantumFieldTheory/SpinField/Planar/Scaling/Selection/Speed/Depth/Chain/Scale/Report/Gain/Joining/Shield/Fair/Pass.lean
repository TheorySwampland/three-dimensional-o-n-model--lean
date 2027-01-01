module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Fair.Reach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Selection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average.Child

/-! For each sampled near mark remove its scalar inverse. The surviving exterior is the ordinary average at the next scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Fair

open Finset
open scoped Classical

open Translation.Reversal (divide recover recurrence Regular marginal convolution pressure diagonal)

variable {E F G : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup G] [Module ℂ G]
    {t : ℂ} {a : Finset Site → ℂ}
    {X Y A B : Finset Site}

open Acceleration.Register (support lattice size mem_support apart_iff)
open Translation.Reversal (gas split_packet split_support support_split table normalizedPacket)
open Translation.Packet (Reading)

variable {D V P : Finset (Finset Site)} {H : ℝ}

open Acceleration.Register (Geometry)
open Stress.Fixed.Construction.Mesh.Root.Block (index)
open Translation.Packet (packets mem_packets labels remaining seedRegister outside)
open Translation.Vacuum (pieces distant)

variable {m : ℕ} {r u δ : ℝ} {Z M W : Finset Site} {T S : Finset (Finset Site)}

open Turn.Draw (Marked Mark Choice assemble output title_singleton mem_output)
variable {v : Marked} {z b : Reading}

open Translation.Reversal (column)
open Translation.Reversal.Average (child)
open Turn.Draw (cost)

def ordinary (m : ℕ) (H : ℝ) (Z : Finset Site) (t : ℂ) (z b : Reading)
    (A : Finset Site) : Reading :=
  Translation.Reversal.Average.lift m H (pieces (lattice H) Z) t
    (normalizedPacket t H (gas H z) fun D => table H b (A ∪ support D))

theorem left (H : ℝ) (t : ℂ) (z b : Reading) (V D R : Finset (Finset Site))
    (hH : 0 ≤ H) (ha : (lattice H).Apart (support V) (support R))
    (hr : Regular t (gas H z) (support V ∪ support R))
    (hs : ∀ Q ⊆ support R, Translation.Reversal.split H Q ⊆ D) :
    Translation.Reversal.markedAt H t z D b (V ∪ R) =
      ∑ A ∈ selection H V D, column t (gas H z) (support V) A *
        normalizedPacket t H (gas H z) (fun P => table H b (A ∪ support P)) R := by
  let e : Finset Site → Word →ₗ[ℂ] ℂ := fun Q => LinearMap.proj Q
  rw [frozen (l := trace H b) (r₀ := e) plug hH ha hr hs
    (fun _ _ _ _ _ => rfl),columns_on_left,map_sum plug,LinearMap.sum_apply]
  refine sum_congr rfl fun A _ => ?_
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul,apply_divide,normalizedPacket]
  have hh : (fun Q => plug (trace H b A) (e Q)) =
      table H (fun P => table H b (A ∪ support P)) := by
    funext Q
    change table H b (A ∪ Q) = table H b (A ∪ support (Translation.Reversal.split H Q))
    rw [support_split]
  rw [hh]

theorem selection_eq (g : Geometry m H r u δ)
    (hv : v.1 ∈ packets H (pieces (lattice H) Z))
    (ht : T ∈ packets H (distant (lattice H) P (M.image (index 0 m) ∪ output m v.2)))
    (hr : Regular t (gas H z) Z) (b : Reading) :
    child m H (pieces (lattice H) Z) (outside H Z M) t z b v T =
      ∑ A ∈ selection H v.1 (outside H Z M),
        column t (gas H z) (support v.1) A * ordinary m H Z t z b A T := by
  simp only [child,Translation.Reversal.Average.pass,ordinary,Translation.Reversal.Average.lift,
    mul_sum]
  rw [sum_comm (s := selection ..)]
  refine sum_congr rfl fun c _ => ?_
  obtain ⟨ha,hu,hk⟩ := separation g hv ht c
  have hd : Disjoint v.1 (assemble c) := by
    refine disjoint_left.mpr fun X hx hy => ?_
    obtain ⟨i,hi⟩ := ((mem_packets.mp hv).2.connected _ hx).1
    exact disjoint_left.mp (disjoint ha) (mem_support.mpr ⟨X,hx,hi⟩)
      (mem_support.mpr ⟨X,hy,hi⟩)
  have hs : size (v.1 ∪ assemble c) = size v.1 + size (assemble c) := sum_union hd
  rw [hs,Nat.add_sub_add_left,left H t z b _ _ _ g.positive.le ha
    (fun A hA => hr A (hA.trans hu)) hk,mul_sum]
  exact sum_congr rfl fun _ _ => by rw [mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Fair
end
