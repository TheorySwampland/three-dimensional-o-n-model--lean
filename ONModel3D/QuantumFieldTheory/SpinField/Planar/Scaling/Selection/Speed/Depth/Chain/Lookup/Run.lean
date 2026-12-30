module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.History.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Segment
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Uniform restart estimates on the running axis. The letters on all
rows use the same terminal table and the original probe at restarts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup

open Critical Filter MeasureTheory NonGaussian Stress
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (one combine)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Meet.Restart
open UniqueCFT.Report (Law)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A]
    {q r m L : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d δ τ freq z t Δ η : ℝ} {g : J → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {U : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits)}

open Reference
open Thermal.Exclusion.Wall.Prediction (Pin pin)

variable [MeasurableSingletonClass A]

def letters (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily)
    (h : Tag.Fits ν ε f R e d) (ψ : RealTest) (freq : ℝ) (g : J → RealTest)
    (m : ℕ) (z t : ℝ) (U : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits)) (L : ℕ) : ℕ → Letters (A × Tag.Bits) :=
  run (accepted ν g m z t L) (Lookup.channel ψ f g m z U)
    (initial ν S (boxUnit hν) (Tagged.reader h ψ freq) m L)

variable (u : Rule hν hS h hψ freq δ τ g m z t U) {H : ℝ} {a k n : ℕ}
include u

theorem Rule.bound (hH : 0 < H) (hp : Pin H)
    (hs : ∀ i, a ≤ i → i < a+k → accepted ν g m z t L i)
    (N : ℕ) (v : Word (A × Tag.Bits) N) :
    let K := Lookup.channel ψ f g m z U
    let Y := initial ν S (boxUnit hν) (Tagged.reader h ψ freq) m L
    |entries (letters hν S h ψ freq g m z t U L (a+k)) (box N) v -
      entries (K.push^[k] (Y a)) (box N) v| ≤ (box N).card * Real.sqrt H * Tagged.allowance k := by
  intro K Y
  let P := accepted ν g m z t L
  let Q := fun i => a ≤ i ∧ P i
  have hh (i) (hi : a ≤ i) (hi' : i < a+k) : P i ∧ Q i :=
    ⟨hs i hi hi',hi,hs i hi hi'⟩
  have hd := u.compare (P := P) (Q := Q) (fun _ x => x) (fun _ x => x.2) hh
  have he := mass_distance hν hH hp
    (masked_repeated hν hS h hψ P freq g m z U L (a+k))
    (masked_repeated hν hS h hψ Q freq g m z U L (a+k))
    (by unfold Tagged.allowance; positivity : 0 ≤ Tagged.allowance k) hd v
  have hz : run Q K Y a = Y a := by
    cases a with
    | zero => rfl
    | succ a => simp only [run,Q,Nat.not_succ_le_self,false_and,↓reduceIte]
  have hi : run Q K Y (a+k) = K.push^[k] (Y a) := by
    rw [iterate K Y (P := Q) (fun i h₁ h₂ => (hh i h₁ h₂).2),hz]
  simp only [masked,mass] at he
  rw [← hi]
  exact he

theorem Rule.restart (hH : 0 < H) (hp : Pin H) (hk : k ≤ n)
    (hs : ∀ i, n-k ≤ i → i < n → accepted ν g m z t L i)
    (N : ℕ) (v : Word (A × Tag.Bits) N) :
    |entries (letters hν S h ψ freq g m z t U L n) (box N) v -
      (masked hν hS h hψ (fun i => n-k ≤ i) freq g m z U L n).mass ν v| ≤
      (box N).card * Real.sqrt H * Tagged.allowance k := by
  let K := Lookup.channel ψ f g m z U
  have hK : Meet.Mixing.Interior K := Lookup.interior ψ f g m z U
  have hb := u.bound hH hp (a := n-k) (k := k) (L := L)
    (fun i hi hi' => hs i hi (by omega)) N v
  have hy := report_restart_mass (ν := ν) hK (Tagged.tight h freq hψ)
    hS (boxUnit hν) L (n-k) k N v
  rw [Nat.sub_add_cancel hk] at hb hy
  unfold masked
  rw [hy]
  exact hb

open Asymptotics
open Meet (PositiveScale)
open Meet.Weight (actual)

theorem Rule.uniform {l : Filter ℕ} {w D : ℕ → ℝ} (hH : 0 < H) (hp : Pin H)
    (hw : PositiveScale l w) (hc : Common l w D)
    (ha : ∀ᶠ n in l, accepted ν g m z t L n) (M : ℕ) :
    ∀ᶠ n in l, ∀ k ≤ M * actual w D n, ∀ N (v : Word (A × Tag.Bits) N),
      |entries (letters hν S h ψ freq g m z t U L n) (box N) v -
        (masked hν hS h hψ (fun i => n-k ≤ i) freq g m z U L n).mass ν v| ≤
        (box N).card * Real.sqrt H * Tagged.allowance k := by
  filter_upwards [hc.contains hw ha M] with n hn k hk N v
  have ht : M * actual w D n < reach (accepted ν g m z t L) n :=
    (Nat.cast_lt (α := ℝ)).mp (by rw [Nat.cast_mul]; exact hn)
  exact u.restart hH hp (hk.trans (ht.le.trans (reach_le_index _ _))) (fun i hi hi' =>
    inside (n := n) (lt_of_le_of_lt (by unfold Nat.dist; omega) ht)) N v

theorem Rule.accuracy {l : Filter ℕ} {w D : ℕ → ℝ} (hw : PositiveScale l w)
    (hc : Common l w D) (ha : ∀ᶠ n in l, accepted ν g m z t L n)
    (N : ℕ) (v : Word (A × Tag.Bits) N) (p : ℕ) :
    (fun n => entries (letters hν S h ψ freq g m z t U L n) (box N) v -
      (masked hν hS h hψ (fun i => n-actual w D n ≤ i) freq g m z U L n).mass ν v) =O[l]
        fun n => w n^p := by
  obtain ⟨C,hC,hpin⟩ := pin Current.bounded_twist
  refine IsBigO.trans ?_ (hc.error hw (Real.log_pos one_lt_two) p)
  apply IsBigO.of_bound ((box N).card * Real.sqrt C * 2)
  filter_upwards [u.uniform hC hpin hw hc ha 1] with n hn
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (Real.exp_pos _).le,neg_mul,Real.exp_neg,
    mul_comm (Real.log 2),Real.exp_natCast_mul,Real.exp_log two_pos,← inv_pow,mul_assoc]
  simpa only [Tagged.allowance,one_div] using hn (actual w D n) (by rw [one_mul]) N v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup
end
