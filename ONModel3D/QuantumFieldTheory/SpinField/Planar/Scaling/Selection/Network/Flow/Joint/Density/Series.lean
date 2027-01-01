module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Factor

/-! Read a shell series after pairing with a fixed direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open MeasureTheory Module
open QFTInfra.Foundation (Point)
open Letter.Period Letter.Period.Magnetic.Germ

variable {κ R J P : Type} [CommRing R] [Algebra ℝ R] [CommRing J] [Algebra ℝ J] [MeasurableSpace P]
    {F : Frame κ} {o : F.Tables} {r : ℕ} {u : Wide}
    {x : (Fin r → ℝ) → Table.Map F.Tone}
    (D : Fin r → MvPowerSeries (Fin r) ℝ) (M : ℕ)
    (π : Reading (Separated.Quotient D M) J) (T : Fin r → J)
    (E : F.Quantity o (Frame.Place r)) (he : E.weight = F.placed r)
    {N : Tuning κ} (σ : P × ℕ → Family) (hσ : Measurable σ)
    (Z : Set ((P × ℕ) × Point 2)) (hZ : MeasurableSet Z)
    (c : Weight (P × ℕ)) (d : Weight (P × Fin r))
    (G : F.Quantity o ℕ) (hG : G.weight = Weight.one)
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o u.width)
    (p : P)

local notation "R₀" => Separated.Quotient D M

theorem row_mul (φ : Reading R J) (a : R) (v : Fin r → R) :
    row φ T (fun i => a * v i) = φ a * row φ T v := by
  simp only [row,map_mul,Finset.mul_sum,mul_assoc]

def result (u : Wide) (x : (Fin r → ℝ) → Table.Map F.Tone)
    (S : F.Quantity o (P × Fin r)) (p : P) :=
  row (R := R₀) π T (fun i => read o u x D M S (p,i))

include hx h₀ in
theorem row_tally (S : F.Quantity o ((P × Fin r) × ℕ))
    (h : ∀ i, Funded S d (p,i)) (μ : Dual ℝ J) :
    HasSum (fun n => μ (π (factor u x D M G n) *
      row (R := R₀) π T (fun i => read o u x D M S ((p,i),n))))
      (μ (result D M π T u x (F.tally S d G hG) p)) := by
  let v n i := factor u x D M G n * read o u x D M S ((p,i),n)
  let w i := read o u x D M (F.tally S d G hG) (p,i)
  have hs := row_sum (R := R₀) (J := J) (ι := Fin r) π T (p := v) (q := w)
    (fun i => tally D M S d G hG hx h₀ (h i)) μ
  exact hs.congr_fun fun n => congrArg μ
    (row_mul (R := R₀) T π _ (fun i => read o u x D M S ((p,i),n))).symm

def staged (m : ℕ) : F.Quantity o ((P × Fin r) × ℕ) :=
  (F.denseAt E he m σ hσ Z hZ (fun _ => 1) measurable_const (fun _ => one_pos) c).pull
    (fun p : (P × Fin r) × ℕ => ((p.1.1,p.2),p.1.2))
    (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst))

def Priced (F : Frame κ) (c : Weight (P × ℕ)) (d : Weight (P × Fin r)) (p : P) : Prop :=
  ∀ (i : Fin r) (n : ℕ), |F.puff n| * c.amp (p,n) *
    Real.exp (max 0 (c.size (p,n) - d.size (p,i))) ≤ F.bound * d.amp (p,i)

theorem funded (m : ℕ) (hp : Priced F c d p) (i : Fin r) :
    Funded (staged E he σ hσ Z hZ c m) d (p,i) := by
  intro n
  change |F.puff n| * (c.amp (p,n) * 1) * _ ≤ _
  rw [mul_one]
  exact hp i n

def Integrates (F : Frame κ) (N : Tuning κ) (σ : P × ℕ → Family)
    (Z : Set ((P × ℕ) × Point 2)) (p : P) (H : Family → Sphere → J)
    (f : ℕ → J) (a : J) : Prop :=
  ∀ μ : Dual ℝ J,
    let g n := F.around N.fine (σ (p,n))
    let v n y := ((g n y).2.val^3)⁻¹ * μ (f n * H (σ (p,n)) (g n y))
    (∀ n, IntegrableOn (v n) {y | ((p,n),y) ∈ Z}) ∧
    HasSum (fun n => ∫ y in {y | ((p,n),y) ∈ Z}, v n y) (μ a)

open Flow.Room (Region SoundAt)

include hx h₀ in
set_option maxHeartbeats 1600000 in
theorem series {H : Family → Sphere → J} {v : ℕ → Family}
    (hc : ∀ n, c.amp (p,n) = F.diagram.amp (v n))
    (hs : ∀ n, c.size (p,n) = F.diagram.size (v n))
    (hp : Priced F c d p)
    (hr : ∀ n, Region F N F.bound (σ (p,n)) (v n) {y | ((p,n),y) ∈ Z} 1)
    (h : ∀ {a : Family × Sphere}, SoundAt F N F.bound a → atPlace u x D M π T E a = H a.1 a.2)
    (hz : ∀ {w : Family}, Flow.Room.Proper F w → w.1 = 0 →
      ∀ g : Sphere, (∃ l : ℤ, g.2.val = F.period^l) → H w g = 0) :
    Integrates F N σ Z p H (fun n => π (factor u x D M G n))
      (result D M π T u x (F.tally (staged E he σ hσ Z hZ c N.fine) d G hG) p) := by
  intro μ g v₀
  let τ n := μ.comp (LinearMap.mulLeft ℝ (π (factor u x D M G n)))
  have hu (n) := region D M π T E he σ hσ Z hZ (fun _ => 1) measurable_const (fun _ => one_pos)
    c hx h₀ (p,n) (hc n) (hs n) (hr n) h hz (τ n)
  have hv := row_tally D M π T d G hG hx h₀ p (staged E he σ hσ Z hZ c N.fine)
    (funded E he σ hσ Z hZ c d p N.fine hp) μ
  exact ⟨fun n => (hu n).1,hv.congr_fun fun n => (hu n).2.symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
